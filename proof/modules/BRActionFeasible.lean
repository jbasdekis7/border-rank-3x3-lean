import BRActionCells
import BRActionTensor

namespace BR.Act
noncomputable section

theorem goodPair (g : G) {E : Plane} (h : GoodPair E) : GoodPair (plane g E) :=
  ⟨(plane_dim g E).trans h.1, slice_mem_plane g h.2.1,
    (prolongA_dim g E).symm ▸ h.2.2.1, (prolongB_dim g E).symm ▸ h.2.2.2⟩

theorem feasible (g : G) {e : Triple} (he : Feasible e) : Feasible (triple g e) :=
  ⟨goodPair g he.1, goodPair (rotG g) he.2.1, goodPair (rotG (rotG g)) he.2.2.1,
    (joint_dim g e).symm ▸ he.2.2.2⟩

theorem feasible_iff (g : G) (e : Triple) : Feasible (triple g e) ↔ Feasible e :=
  ⟨fun h => by simpa only [triple_inv_apply] using (feasible g⁻¹ h),
    feasible g⟩

open OMA.S_aist_border_rank_3x3_matrix_multiplication

theorem matMul_slice (s : I) : (fun p q => matMul p q s) = slice s.2 s.1 := by
  funext p q
  simp only [matMul, slice, and_comm, and_left_comm, and_assoc, eq_comm]

theorem tensor_matMul (g : G) : tensor g matMul = matMul := by
  have cut (r : I) : (fun p q => tensor g matMul p q r) =
      ∑ k : I, (factor g.2.2 g.1).val r k • pair g (slice k.2 k.1) := by
    change (fun p q => act3 _ _ _ matMul p q r) = _
    rw [slice_act3]
    simp only [matMul_slice, pair]
  funext ⟨a,b⟩ ⟨c,d⟩ ⟨l,m⟩
  have hv := congrFun (congrFun (cut (l,m)) (a,b)) (c,d)
  change tensor g matMul (a,b) (c,d) (l,m) = _ at hv
  rw [hv]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, factor_entry, pair_slice_entry,
    Fintype.sum_prod_type]
  by_cases he : b = c
  · subst c
    simp only [if_true]
    calc
      _ = (g.2.2.val * g.2.2.inv) l d * (g.1.val * g.1.inv) a m := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by
        rw [g.2.2.val_inv, g.1.val_inv]
        simp [Matrix.one_apply, matMul, eq_comm, mul_ite, ite_and]
        split_ifs <;> rfl
  · simp [he, matMul]

end
end BR.Act
