import BRActionLinear

namespace BR.Act
noncomputable section

private theorem sum_rotate (f : I → I → I → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f i j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

def rotT : T ≃ₗ[ℂ] T where
  toFun x j k i := x i j k
  invFun x i j k := x j k i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotT_act3 (a b c : GI) (x : T) :
    rotT (act3 a b c x) = act3 b c a (rotT x) := by
  funext q r p
  change act3 a b c x p q r = act3 b c a (rotT x) q r p
  simp only [act3_apply, Finset.mul_sum]
  rw [sum_rotate]
  simp only [rotT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mul_left_comm,
    mul_comm, mul_assoc]

theorem rotT_tensor (g : G) (x : T) : rotT (tensor g x) = tensor (rotG g) (rotT x) :=
  rotT_act3 _ _ _ _

theorem slice_act3 (a b c : GI) (x : T) (r : I) :
    (fun p q => act3 a b c x p q r) =
      ∑ k, c.val r k • act2 a b (fun p q => x p q k) := by
  funext p q
  simp only [act3_apply, act2_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  symm
  rw [sum_rotate]
  simp only [mul_left_comm, mul_comm, mul_assoc]

private theorem slice_act_mem (a b c : GI) (E : Plane) (x : T)
    (hx : ∀ r, (fun p q => x p q r) ∈ E) (r : I) :
    (fun p q => act3 a b c x p q r) ∈ E.map (act2 a b).toLinearMap := by
  rw [slice_act3]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ ⟨_, hx k, rfl⟩)

private theorem act3_sym23 (a b : GI) (x : T) (h : ∀ p q r, x p q r = x p r q)
    (p q r : I) : act3 a b b x p q r = act3 a b b x p r q := by
  simp only [act3_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j k]
  ring

private theorem act3_sym13 (a b : GI) (x : T) (h : ∀ p q r, x p q r = x r q p)
    (p q r : I) : act3 a b a x p q r = act3 a b a x r q p := by
  change rotT (act3 a b a x) q r p = rotT (act3 a b a x) q p r
  rw [rotT_act3]
  exact act3_sym23 b a (rotT x) (fun j k i => h i j k) q r p

theorem prolongA_mem (a b : GI) {E : Plane} {x : T} (hx : x ∈ prolongA E) :
    act3 a b a x ∈ prolongA (E.map (act2 a b).toLinearMap) :=
  ⟨slice_act_mem _ _ _ _ _ hx.1, act3_sym13 _ _ _ hx.2⟩

theorem prolongB_mem (a b : GI) {E : Plane} {x : T} (hx : x ∈ prolongB E) :
    act3 a b b x ∈ prolongB (E.map (act2 a b).toLinearMap) :=
  ⟨slice_act_mem _ _ _ _ _ hx.1, act3_sym23 _ _ _ hx.2⟩

theorem rotT_joint {e : Triple} {x : T} (hx : x ∈ joint e.ab e.bc e.ca) :
    rotT x ∈ joint e.bc e.ca e.ab := ⟨hx.2.1, hx.2.2, hx.1⟩

theorem tensor_joint (g : G) {e : Triple} {x : T} (hx : x ∈ joint e.ab e.bc e.ca) :
    tensor g x ∈ joint (triple g e).ab (triple g e).bc (triple g e).ca := by
  refine ⟨slice_act_mem _ _ _ _ _ hx.1, ?_, ?_⟩
  · intro p
    change (fun q r => rotT (tensor g x) q r p) ∈ plane (rotG g) e.bc
    rw [rotT_tensor]
    exact slice_act_mem _ _ _ _ (rotT x) hx.2.1 p
  · intro q
    change (fun r p => rotT (rotT (tensor g x)) r p q) ∈ plane (rotG (rotG g)) e.ca
    rw [rotT_tensor, rotT_tensor]
    exact slice_act_mem _ _ _ _ (rotT (rotT x)) hx.2.2 q

private theorem dim_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : V ≃ₗ[ℂ] V) (X Y : Submodule ℂ V) (h : ∀ x ∈ X, f x ∈ Y) :
    Module.finrank ℂ X ≤ Module.finrank ℂ Y := by
  rw [← f.finrank_map_eq X]
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem plane_dim (g : G) (E : Plane) : Module.finrank ℂ (plane g E) = Module.finrank ℂ E :=
  (pair g).finrank_map_eq E

theorem plane_inv_apply (g : G) (E : Plane) : plane g⁻¹ (plane g E) = E := by
  rw [← plane_mul, inv_mul_cancel, plane_one]

theorem triple_inv_apply (g : G) (e : Triple) : triple g⁻¹ (triple g e) = e := by
  rw [← triple_mul, inv_mul_cancel, triple_one]

theorem prolongA_dim (g : G) (E : Plane) :
    Module.finrank ℂ (prolongA (plane g E)) = Module.finrank ℂ (prolongA E) := by
  have mono (f : G) (X : Plane) :
      Module.finrank ℂ (prolongA X) ≤ Module.finrank ℂ (prolongA (plane f X)) :=
    dim_le (act3 (factor f.1 f.2.1) (factor f.2.1 f.2.2) (factor f.1 f.2.1)) _ _
      (fun _ hx => prolongA_mem _ _ hx)
  refine le_antisymm ?_ (mono g E)
  have back := mono g⁻¹ (plane g E)
  rwa [plane_inv_apply] at back

theorem prolongB_dim (g : G) (E : Plane) :
    Module.finrank ℂ (prolongB (plane g E)) = Module.finrank ℂ (prolongB E) := by
  have mono (f : G) (X : Plane) :
      Module.finrank ℂ (prolongB X) ≤ Module.finrank ℂ (prolongB (plane f X)) :=
    dim_le (act3 (factor f.1 f.2.1) (factor f.2.1 f.2.2) (factor f.2.1 f.2.2)) _ _
      (fun _ hx => prolongB_mem _ _ hx)
  refine le_antisymm ?_ (mono g E)
  have back := mono g⁻¹ (plane g E)
  rwa [plane_inv_apply] at back

theorem joint_dim (g : G) (e : Triple) :
    Module.finrank ℂ (joint (triple g e).ab (triple g e).bc (triple g e).ca) =
    Module.finrank ℂ (joint e.ab e.bc e.ca) := by
  have mono (f : G) (d : Triple) : Module.finrank ℂ (joint d.ab d.bc d.ca) ≤
      Module.finrank ℂ (joint (triple f d).ab (triple f d).bc (triple f d).ca) :=
    dim_le (tensor f) _ _ (fun _ hx => tensor_joint f hx)
  refine le_antisymm ?_ (mono g e)
  have back := mono g⁻¹ (triple g e)
  rwa [triple_inv_apply] at back

theorem rot_joint_dim (e : Triple) :
    Module.finrank ℂ (joint e.bc e.ca e.ab) = Module.finrank ℂ (joint e.ab e.bc e.ca) := by
  have mono (d : Triple) : Module.finrank ℂ (joint d.ab d.bc d.ca) ≤
      Module.finrank ℂ (joint d.bc d.ca d.ab) :=
    dim_le rotT _ _ (fun _ hx => rotT_joint hx)
  exact le_antisymm ((mono (rot e)).trans (mono (rot (rot e)))) (mono e)

theorem rot_feasible {e : Triple} (h : Feasible e) : Feasible (rot e) :=
  ⟨h.2.1, h.2.2.1, h.1, (rot_joint_dim e).symm ▸ h.2.2.2⟩

end
end BR.Act
