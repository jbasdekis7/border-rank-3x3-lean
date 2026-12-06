import BRCore

namespace BR.Wedge

open scoped TensorProduct

noncomputable section

abbrev V := I → ℂ
abbrev Square := ↥(⋀[ℂ]^2 V)
abbrev Pair := Set.powersetCard (Fin 9) 2

def flat : I ≃ Fin 9 := finProdFinEquiv

def index (s : Pair) (i : Fin 2) : I :=
  flat.symm (Set.powersetCard.ofFinEmbEquiv.symm s i)

private theorem ordered {p r : I} (h : flat p < flat r) :
    ∃ s : Pair, index s 0 = p ∧ index s 1 = r := by
  let e : Fin 2 ↪o Fin 9 := OrderEmbedding.ofStrictMono ![flat p, flat r] (by simpa using h)
  refine ⟨Set.powersetCard.ofFinEmbEquiv e, ?_, ?_⟩
  all_goals
    rw [index, Equiv.symm_apply_apply]
    exact flat.symm_apply_apply _

def basis : Module.Basis (Fin 9) ℂ V := (Pi.basisFun ℂ I).reindex flat

def squareCoords : Square ≃ₗ[ℂ] (Pair → ℂ) := (basis.exteriorPower 2).equivFun

def targetCoords : Square ⊗[ℂ] V ≃ₗ[ℂ] (I → Pair → ℂ) :=
  (TensorProduct.piScalarRight ℂ ℂ Square I).trans
    (LinearEquiv.piCongrRight fun _ => squareCoords)

private def minors : T →ₗ[ℂ] (I → Pair → ℂ) where
  toFun v q s := v (index s 0) q (index s 1) - v (index s 1) q (index s 0)
  map_add' v w := by
    funext q s
    exact add_sub_add_comm _ _ _ _
  map_smul' c v := by
    funext q s
    exact (mul_sub c _ _).symm

private def project : T →ₗ[ℂ] Square ⊗[ℂ] V := targetCoords.symm.toLinearMap.comp minors

private theorem project_zero (v : T) :
    project v = 0 ↔ ∀ p q r, v p q r = v r q p := by
  change targetCoords.symm (minors v) = 0 ↔ _
  rw [← targetCoords.symm.map_zero, targetCoords.symm.injective.eq_iff]
  constructor
  · intro hv p q r
    have hlt (i j : I) (h : flat i < flat j) : v i q j = v j q i := by
      obtain ⟨s, hi, hj⟩ := ordered h
      have hs := congrFun (congrFun hv q) s
      change v (index s 0) q (index s 1) - v (index s 1) q (index s 0) = 0 at hs
      simpa only [hi, hj, sub_eq_zero] using hs
    rcases lt_trichotomy (flat p) (flat r) with h | h | h
    · exact hlt p r h
    · obtain rfl := flat.injective h
      rfl
    · exact (hlt r p h).symm
  · intro h
    funext q s
    exact sub_eq_zero.mpr (h _ _ _)

private def unpack (E : Plane) : (I → E) →ₗ[ℂ] T where
  toFun v p q r := (v r).1 p q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tensorCoords (E : Plane) : E ⊗[ℂ] V →ₗ[ℂ] T :=
  (unpack E).comp (TensorProduct.piScalarRight ℂ ℂ E I).toLinearMap

private theorem tensor_injective (E : Plane) : Function.Injective (tensorCoords E) := by
  intro x y h
  apply (TensorProduct.piScalarRight ℂ ℂ E I).injective
  funext r
  apply Subtype.ext
  exact funext fun p => funext fun q => congrFun (congrFun (congrFun h p) q) r

private theorem tensor_mem (E : Plane) (x : E ⊗[ℂ] V) (r : I) :
    (fun p q => tensorCoords E x p q r) ∈ E :=
  ((TensorProduct.piScalarRight ℂ ℂ E I) x r).property

private def swap : T →ₗ[ℂ] T where
  toFun v p q r := v q p r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mapA (E : Plane) : E ⊗[ℂ] V →ₗ[ℂ] Square ⊗[ℂ] V := project.comp (tensorCoords E)

def mapB (E : Plane) : E ⊗[ℂ] V →ₗ[ℂ] Square ⊗[ℂ] V := project.comp (swap.comp (tensorCoords E))

private def identify (E : Plane) (f : E ⊗[ℂ] V →ₗ[ℂ] Square ⊗[ℂ] V) (K : Submodule ℂ T)
    (hm : ∀ x, x ∈ LinearMap.ker f ↔ tensorCoords E x ∈ K)
    (hs : ∀ v ∈ K, ∀ r, (fun p q => v p q r) ∈ E) : LinearMap.ker f ≃ₗ[ℂ] K :=
  (LinearEquiv.ofEq _ _ (Submodule.ext hm)).trans
    (Submodule.comap_equiv_self_of_inj_of_le (tensor_injective E) (by
      intro v hv
      let slices (r : I) : E := ⟨fun p q => v p q r, hs v hv r⟩
      let e := TensorProduct.piScalarRight ℂ ℂ E I
      exact ⟨e.symm slices, congrArg (unpack E) (e.apply_symm_apply slices)⟩))

def kerEquivA (E : Plane) : LinearMap.ker (mapA E) ≃ₗ[ℂ] prolongA E :=
  identify E _ _ (fun x => by
    change project (tensorCoords E x) = 0 ↔ _ ∧ _
    rw [project_zero]
    exact ⟨fun h => ⟨tensor_mem E x, h⟩, And.right⟩) (fun _ h => h.1)

def kerEquivB (E : Plane) : LinearMap.ker (mapB E) ≃ₗ[ℂ] prolongB E :=
  identify E _ _ (fun x => by
    change project (swap (tensorCoords E x)) = 0 ↔ _ ∧ _
    rw [project_zero]
    exact ⟨fun h => ⟨tensor_mem E x, fun p q r => h q p r⟩,
      fun h p q r => h.2 q p r⟩) (fun _ h => h.1)

theorem kerEquivA_apply (E : Plane) (u : LinearMap.ker (mapA E)) :
    (kerEquivA E u).1 = tensorCoords E u.1 := rfl

theorem kerEquivB_apply (E : Plane) (u : LinearMap.ker (mapB E)) :
    (kerEquivB E u).1 = tensorCoords E u.1 := rfl

theorem squareCoords_wedge (x z : V) (s : Pair) :
    squareCoords (exteriorPower.ιMulti ℂ 2 ![x, z]) s =
      x (index s 0) * z (index s 1) - x (index s 1) * z (index s 0) := by
  change (basis.exteriorPower 2).equivFun _ s = _
  rw [Module.Basis.equivFun_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
  simp [Module.Basis.coord_apply, basis, index]

theorem tensorCoords_tmul (E : Plane) (e : E) (z : V) (p q r : I) :
    tensorCoords E (e ⊗ₜ[ℂ] z) p q r = z r * e.1 p q := by
  change ((TensorProduct.piScalarRight ℂ ℂ E I) (e ⊗ₜ[ℂ] z) r).1 p q = _
  rw [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  rfl

private theorem project_coords (v : T) (q : I) (s : Pair) :
    targetCoords (project v) q s = v (index s 0) q (index s 1) - v (index s 1) q (index s 0) :=
  congrFun (congrFun (targetCoords.apply_symm_apply (minors v)) q) s

theorem mapA_tmul (E : Plane) (e : E) (z : V) (q : I) :
    TensorProduct.piScalarRight ℂ ℂ Square I (mapA E (e ⊗ₜ[ℂ] z)) q =
      exteriorPower.ιMulti ℂ 2 ![fun p => e.1 p q, z] := by
  apply squareCoords.injective
  funext s
  change targetCoords (project (tensorCoords E (e ⊗ₜ[ℂ] z))) q s = _
  rw [project_coords, squareCoords_wedge]
  simp only [tensorCoords_tmul, mul_comm]

theorem mapB_tmul (E : Plane) (e : E) (z : V) (p : I) :
    TensorProduct.piScalarRight ℂ ℂ Square I (mapB E (e ⊗ₜ[ℂ] z)) p =
      exteriorPower.ιMulti ℂ 2 ![fun q => e.1 p q, z] := by
  apply squareCoords.injective
  funext s
  change targetCoords (project (swap (tensorCoords E (e ⊗ₜ[ℂ] z)))) p s = _
  rw [project_coords, squareCoords_wedge]
  change tensorCoords E (e ⊗ₜ[ℂ] z) p (index s 0) (index s 1) -
    tensorCoords E (e ⊗ₜ[ℂ] z) p (index s 1) (index s 0) = _
  simp only [tensorCoords_tmul, mul_comm]

theorem mapA_rankOne (E : Plane) (e : E) (x y z : V) (he : ∀ p q, e.1 p q = x p * y q) :
    mapA E (e ⊗ₜ[ℂ] z) = exteriorPower.ιMulti ℂ 2 ![x, z] ⊗ₜ[ℂ] y := by
  apply (TensorProduct.piScalarRight ℂ ℂ Square I).injective
  funext q
  rw [mapA_tmul, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have h : (fun p => e.1 p q) = y q • x := funext fun p => (he p q).trans (mul_comm _ _)
  rw [h]
  exact (exteriorPower.ιMulti ℂ 2).map_vecCons_smul ![z] (y q) x

theorem mapB_rankOne (E : Plane) (e : E) (x y z : V) (he : ∀ p q, e.1 p q = x p * y q) :
    mapB E (e ⊗ₜ[ℂ] z) = exteriorPower.ιMulti ℂ 2 ![y, z] ⊗ₜ[ℂ] x := by
  apply (TensorProduct.piScalarRight ℂ ℂ Square I).injective
  funext p
  rw [mapB_tmul, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul]
  have h : (fun q => e.1 p q) = x p • y := funext (he p)
  rw [h]
  exact (exteriorPower.ιMulti ℂ 2).map_vecCons_smul ![z] (x p) y

end

end BR.Wedge
