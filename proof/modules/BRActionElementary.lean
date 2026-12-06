import BRActionGroups
import BRActionCells

namespace BR.Act
noncomputable section
open Matrix Polynomial

theorem pair_shearU (i j : D) (h : i ≠ j) (t : ℂ) (x : P) (p q : I) :
    pair (atU (shear i j h t)) x p q =
      x p q + if p.1 = i then t * x (j,p.2) q else 0 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atU]
  change (transvection i j t * Matrix.of (fun z (_ : D) => x (z,b) (c,d))) a d = _
  by_cases h' : a = i <;> simp [h']

theorem pair_shearW (i j : D) (h : i ≠ j) (t : ℂ) (x : P) (p q : I) :
    pair (atW (shear i j h t)) x p q =
      x p q - if q.2 = j then t * x p (q.1,i) else 0 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atW]
  change (∑ k, transvection i j (-t) k d * x (a,b) (c,k)) = _
  conv_lhs => enter [2,k]; rw [mul_comm]
  change (Matrix.of (fun (_ : D) z => x (a,b) (c,z)) * transvection i j (-t)) a d = _
  by_cases h' : d = j <;> simp [h', sub_eq_add_neg]

theorem pair_shearV (i j : D) (h : i ≠ j) (t : ℂ) (x : P) (p q : I) :
    pair (atV (shear i j h t)) x p q = x p q +
      t * ((if q.1 = i then x p (j,q.2) else 0) - (if p.2 = j then x (p.1,i) q else 0)) -
      t^2 * (if q.1 = i ∧ p.2 = j then x (p.1,i) (j,q.2) else 0) := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atV]
  change (transvection i j t * cell x a d * transvection i j (-t)) c b = _
  by_cases hc : c = i <;> by_cases hb : b = j <;> simp [hc, hb, cell]
  all_goals ring

theorem pair_scaleU (i : D) (t : ℂˣ) (x : P) (p q : I) :
    pair (atU (scale i t)) x p q = (if p.1 = i then (t : ℂ) else 1) * x p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atU]
  change (diagonal (fun z => (diagEntry i t z : ℂ)) *
    Matrix.of (fun z (_ : D) => x (z,b) (c,d))) a d = _
  rw [diagonal_mul]
  by_cases ha : a = i <;> simp [diagEntry, ha]

theorem pair_scaleW (i : D) (t : ℂˣ) (x : P) (p q : I) :
    pair (atW (scale i t)) x p q = (if q.2 = i then (t : ℂ)⁻¹ else 1) * x p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atW]
  change (∑ k, diagonal (fun z => (diagEntry i t z : ℂ)⁻¹) k d * x (a,b) (c,k)) = _
  simp [diagonal_apply, ite_mul]
  by_cases hd : d = i <;> simp [diagEntry, hd]

theorem pair_scaleV (i : D) (t : ℂˣ) (x : P) (p q : I) :
    pair (atV (scale i t)) x p q = (if q.1 = i then (t : ℂ) else 1) *
      (if p.2 = i then (t : ℂ)⁻¹ else 1) * x p q := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rw [pair_atV]
  change (diagonal (fun z => (diagEntry i t z : ℂ)) * cell x a d *
    diagonal (fun z => (diagEntry i t z : ℂ)⁻¹)) c b = _
  rw [mul_diagonal, diagonal_mul]
  by_cases hc : c = i <;> by_cases hb : b = i <;> simp [hc,hb,diagEntry,cell,mul_right_comm]
  all_goals ring

theorem pair_shear_poly (n i j : D) (h : i ≠ j) (x : P) (p q : I) :
    ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t = pair (place n (shear i j h t)) x p q := by
  fin_cases n
  · refine ⟨C (x p q) + X * C (if p.1 = i then x (j,p.2) q else 0), ?_⟩
    intro t
    change _ = pair (atU _) x p q
    rw [pair_shearU]
    simp only [eval_add, eval_mul, eval_X, eval_C, mul_ite, mul_zero]
  · refine ⟨C (x p q) +
      X * C ((if q.1 = i then x p (j,q.2) else 0) - (if p.2 = j then x (p.1,i) q else 0)) -
      X^2 * C (if q.1 = i ∧ p.2 = j then x (p.1,i) (j,q.2) else 0), ?_⟩
    intro t
    change _ = pair (atV _) x p q
    rw [pair_shearV]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  · refine ⟨C (x p q) - X * C (if q.2 = j then x p (q.1,i) else 0), ?_⟩
    intro t
    change _ = pair (atW _) x p q
    rw [pair_shearW]
    simp only [eval_sub, eval_mul, eval_X, eval_C, mul_ite, mul_zero]

theorem pair_scale_poly (n i : D) (x : P) (p q : I) :
    ∃ f : Polynomial ℂ, ∀ t : ℂˣ,
      f.eval (t : ℂ) = (t : ℂ) * pair (place n (scale i t)) x p q := by
  fin_cases n
  · refine ⟨(if p.1 = i then X^2 else X) * C (x p q), ?_⟩
    intro t
    change _ = _ * pair (atU _) x p q
    rw [pair_scaleU]
    by_cases hp : p.1 = i <;> simp [hp, pow_two, mul_assoc]
    all_goals ring
  · refine ⟨(if q.1 = i then (if p.2 = i then X else X^2)
      else (if p.2 = i then 1 else X)) * C (x p q), ?_⟩
    intro t
    change _ = _ * pair (atV _) x p q
    rw [pair_scaleV]
    by_cases hq : q.1 = i <;> by_cases hp : p.2 = i <;>
      simp [hp,hq,pow_two,← mul_assoc]
    all_goals ring
  · refine ⟨(if q.2 = i then 1 else X) * C (x p q), ?_⟩
    intro t
    change _ = _ * pair (atW _) x p q
    rw [pair_scaleW]
    by_cases hq : q.2 = i <;> simp [hq]
    all_goals ring

end
end BR.Act
