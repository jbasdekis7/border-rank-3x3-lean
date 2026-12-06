import BRLaurentPlane

namespace BR.Borel

open Set Filter
open scoped Pointwise

def PolynomialOrbit (σ : ℂ → P ≃ₗ[ℂ] P) : Prop :=
  ∃ d : ℕ, ∀ x : P, ∀ i j : I, ∃ p : Polynomial ℂ, ∀ z : ℂ, z ≠ 0 →
    p.eval z = z^d * σ z x i j

theorem orbit_plane_limit {σ : ℂ → P ≃ₗ[ℂ] P} (hp : PolynomialOrbit σ)
    {E : Plane} (hE : Module.finrank ℂ E = 16) :
    ∃ W : Plane, ∀ a b : ℂ, a ≠ 0 →
      PlaneLimit atTop (fun n : ℕ => E.map (σ (a*n+b)).toLinearMap) W := by
  classical
  let b := Module.finBasisOfFinrankEq ℂ E hE
  let v : Fin 16 → P := E.subtype ∘ b
  have hv : LinearIndependent ℂ v := b.linearIndependent.map' E.subtype E.ker_subtype
  have hspan : Submodule.span ℂ (range v) = E := by
    have h := congrArg (Submodule.map E.subtype) b.span_eq
    simpa only [v, Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      Submodule.range_subtype] using h
  obtain ⟨d, hpol⟩ := hp
  choose X hX using fun (k : Fin 16) (i j : I) => hpol (v k) i j
  have Xz (z : ℂ) (hz : z ≠ 0) :
      (fun k i j => (X k i j).eval z) = fun k => z^d • σ z (v k) := by
    funext k i j
    exact hX k i j z hz
  have h1 : LinearIndependent ℂ (fun k i j => (X k i j).eval 1) := by
    rw [Xz 1 one_ne_zero]
    simp only [one_pow, one_smul]
    exact hv.map' (σ 1).toLinearMap (σ 1).ker
  have hs (z : ℂ) (hz : z ≠ 0) : Submodule.span ℂ (range (fun k i j => (X k i j).eval z)) =
      E.map (σ z).toLinearMap := by
    rw [Xz z hz, ← smul_set_range, Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr
      (pow_ne_zero d hz)), ← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨W, hW⟩ := polyPlaneLimit_affine X 1 h1
  refine ⟨W, fun a b ha => (hW a b ha).congr ?_⟩
  exact ((affineNat_cobounded a b ha).eventually_ne_cobounded 0).mono (fun n hn => hs (a*n+b) hn)

end BR.Borel
