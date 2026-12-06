import BRActionLinear

namespace BR.Act
noncomputable section
open Matrix

def shear (i j : D) (h : i ≠ j) (t : ℂ) : GL3 :=
  ⟨transvection i j t, transvection i j (-t),
    by simp [transvection_mul_transvection_same, h],
    by simp [transvection_mul_transvection_same, h]⟩

def diagEntry (i : D) (t : ℂˣ) (j : D) : ℂˣ := if j = i then t else 1

def scale (i : D) (t : ℂˣ) : GL3 :=
  ⟨diagonal (fun j => (diagEntry i t j : ℂ)),
    diagonal (fun j => (diagEntry i t j : ℂ)⁻¹),
    by rw [diagonal_mul_diagonal]; simp,
    by rw [diagonal_mul_diagonal]; simp⟩

def upper : Subgroup GL3 where
  carrier := {g | g.val.BlockTriangular id}
  one_mem' := blockTriangular_one
  mul_mem' := fun ha hb => ha.mul hb
  inv_mem' := by
    intro g hg
    let _ := g.invertible
    change (↑g⁻¹ : Matrix D D ℂ).BlockTriangular id
    rw [GeneralLinearGroup.coe_inv]
    exact blockTriangular_inv_of_blockTriangular hg

theorem shear_upper {i j : D} (h : i < j) (t : ℂ) : shear i j h.ne t ∈ upper :=
  blockTriangular_transvection (b := id) h.le t

theorem scale_upper (i : D) (t : ℂˣ) : scale i t ∈ upper := blockTriangular_diagonal _

theorem place_mul (n : D) (g h : GL3) : place n (g*h) = place n g * place n h := by
  fin_cases n <;> simp [place, atU, atV, atW, Prod.mul_def]

theorem place_comm {m n : D} (hmn : m ≠ n) (g h : GL3) :
    place m g * place n h = place n h * place m g := by
  fin_cases m <;> fin_cases n <;> simp_all [place, atU, atV, atW, Prod.mul_def]

theorem rotG_place (n : D) (g : GL3) : rotG (place n g) = place (n+2) g := by
  fin_cases n <;> rfl

theorem pair_commute {m n : D} (h : m ≠ n) (u v : GL3) (x : P) :
    pair (place m u) (pair (place n v) x) = pair (place n v) (pair (place m u) x) := by
  rw [← pair_mul, place_comm h, pair_mul]

theorem triple_commute {m n : D} (h : m ≠ n) (u v : GL3) (e : Triple) :
    triple (place m u) (triple (place n v) e) = triple (place n v) (triple (place m u) e) := by
  rw [← triple_mul, place_comm h, triple_mul]

end
end BR.Act
