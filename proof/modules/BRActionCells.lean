import BRActionLinear

namespace BR.Act
noncomputable section
open Matrix

def cell (x : P) (a d : D) : Matrix D D ℂ := fun c b => x (a,b) (c,d)

theorem pair_atU (g : GL3) (x : P) (a b c d : D) :
    pair (atU g) x (a,b) (c,d) = ∑ i, g.val a i * x (i,b) (c,d) := by
  simp [pair, act2_apply, atU, factor_entry, Fintype.sum_prod_type, one_apply,
    mul_ite, ite_mul]

theorem pair_atW (g : GL3) (x : P) (a b c d : D) :
    pair (atW g) x (a,b) (c,d) = ∑ k, g.inv k d * x (a,b) (c,k) := by
  simp [pair, act2_apply, atW, factor_entry, Fintype.sum_prod_type, one_apply,
    ite_mul]

theorem pair_atV (g : GL3) (x : P) (a b c d : D) :
    pair (atV g) x (a,b) (c,d) = (g.val * cell x a d * g.inv) c b := by
  simp [pair, act2_apply, atV, factor_entry, Fintype.sum_prod_type, one_apply,
    mul_ite, ite_mul, mul_apply, cell, mul_comm]

theorem pair_uvw (g : G) (x : P) :
    pair g x = pair (atU g.1) (pair (atW g.2.2) (pair (atV g.2.1) x)) := by
  rw [← pair_mul, ← pair_mul]
  congr 2
  rcases g with ⟨u,v,w⟩
  simp [atU, atV, atW, Prod.mul_def]

private theorem cell_slice (i k a d : D) :
    cell (slice i k) a d = if a = i ∧ d = k then 1 else 0 := by
  ext c b
  by_cases h : a = i ∧ d = k
  · simp [cell, slice, h.1, h.2, one_apply, eq_comm]
  · simp [cell, slice, h]
    aesop

theorem pair_slice_entry (g : G) (i k a b c d : D) :
    pair g (slice i k) (a,b) (c,d) =
      if b = c then g.1.val a i * g.2.2.inv k d else 0 := by
  have middle (u v : D) : (g.2.1.val * cell (slice i k) u v * g.2.1.inv) c b =
      if u = i then (if v = k then (if c = b then 1 else 0) else 0) else 0 := by
    rw [cell_slice]
    by_cases hu : u = i <;> by_cases hv : v = k <;> simp [hu,hv,one_apply]
  rw [pair_uvw, pair_atU]
  simp_rw [pair_atW, pair_atV, middle]
  by_cases e : b = c
  · subst c
    simp [mul_ite, Finset.sum_ite_irrel]
  · simp [e, Ne.symm e]

theorem pair_slice (g : G) (i k : D) : pair g (slice i k) =
    ∑ a, ∑ d, (g.1.val a i * g.2.2.inv k d) • slice a d := by
  funext p q
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_slice_entry]
  simp [slice, mul_ite, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_and]

theorem slice_mem_plane (g : G) {E : Plane} (h : ∀ i k, slice i k ∈ E) (i k : D) :
    slice i k ∈ plane g E := by
  refine ⟨pair g⁻¹ (slice i k), ?_, ?_⟩
  · rw [pair_slice]
    exact E.sum_mem (fun a _ => E.sum_mem (fun d _ => E.smul_mem _ (h a d)))
  · change pair g (pair g⁻¹ (slice i k)) = slice i k
    rw [← pair_mul, mul_inv_cancel, pair_one]
    rfl

end
end BR.Act
