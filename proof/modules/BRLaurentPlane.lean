import BRLaurent
import BRPlaneLimits

namespace BR

open Bornology Filter Matrix Polynomial Set Topology

private def frameCurry : ((I × I) → ℂ) ≃ₗ[ℂ] P where
  toFun := Function.curry
  invFun := Function.uncurry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem curry_frame_span (A : Matrix (I × I) (Fin 16) ℂ) :
    (frameSpan A).map frameCurry.toLinearMap =
      Submodule.span ℂ (Set.range (fun k i j => A (i, j) k)) := by
  rw [frameSpan, Submodule.map_span, ← Set.range_comp]
  rfl

theorem FrameLimit.plane {F : ℂ → Matrix (I × I) (Fin 16) ℂ} (L : FrameLimit F) :
    PlaneLimit (cobounded ℂ)
      (fun z => Submodule.span ℂ (Set.range (fun k i j => F z (i, j) k)))
      (Submodule.span ℂ (Set.range (fun k i j => L.V (i, j) k))) := by
  refine ⟨fun z k i j => L.U z (i, j) k, fun k i j => L.V (i, j) k, ?_, rfl,
    L.independent.map' frameCurry.toLinearMap (LinearMap.ker_eq_bot.mpr frameCurry.injective), ?_⟩
  · filter_upwards [L.regular] with z hz
    have h := congrArg (Submodule.map frameCurry.toLinearMap) hz.2
    simpa only [curry_frame_span] using h.symm
  · exact tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp L.limit (i, j)) k

theorem polyPlaneLimit
    (X : Fin 16 → I → I → Polynomial ℂ) (z₀ : ℂ)
    (h : LinearIndependent ℂ (fun k i j => (X k i j).eval z₀)) :
    ∃ W : Plane, PlaneLimit (cobounded ℂ)
      (fun z => Submodule.span ℂ (Set.range (fun k i j => (X k i j).eval z))) W := by
  let A : Matrix (I × I) (Fin 16) (Polynomial ℂ) := fun ij k => X k ij.1 ij.2
  have hi : LinearIndependent ℂ (A.map (Polynomial.eval z₀)).col :=
    h.map' frameCurry.symm.toLinearMap (LinearMap.ker_eq_bot.mpr frameCurry.symm.injective)
  obtain ⟨L⟩ := polyFrameLimit A z₀ hi
  exact ⟨_, L.plane⟩

theorem polyPlaneLimit_affine
    (X : Fin 16 → I → I → Polynomial ℂ) (z₀ : ℂ)
    (h : LinearIndependent ℂ (fun k i j => (X k i j).eval z₀)) :
    ∃ W : Plane, ∀ a b : ℂ, a ≠ 0 → PlaneLimit atTop
      (fun n : ℕ => Submodule.span ℂ (Set.range (fun k i j => (X k i j).eval (a * n + b)))) W := by
  obtain ⟨W, hW⟩ := polyPlaneLimit X z₀ h
  exact ⟨W, fun a b ha => hW.comp (affineNat_cobounded a b ha)⟩

end BR
