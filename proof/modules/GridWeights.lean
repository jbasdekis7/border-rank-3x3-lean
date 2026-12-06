import BRCore

noncomputable section
open scoped BigOperators
namespace BR.Grid

abbrev M := D → D → ℂ
abbrev Cart := ℂ × ℂ

def block (i k : D) (x : P) : M := fun h j => x (i,j) (h,k)

def put (i k : D) (m : M) : P := fun p q =>
  if p.1 = i then if q.2 = k then m q.1 p.2 else 0 else 0

def putL (i k : D) : M →ₗ[ℂ] P where
  toFun := put i k
  map_add' x y := by
    funext p q
    by_cases h : p.1 = i <;> by_cases h' : q.2 = k <;> simp [put,h,h']
  map_smul' t x := by
    funext p q
    by_cases h : p.1 = i <;> by_cases h' : q.2 = k <;> simp [put,h,h']

def cell (E : Plane) (i k : D) : Submodule ℂ M := E.comap (putL i k)

def scaleU (u : D) (t : ℂ) (x : P) : P :=
  fun p q => (if p.1 = u then t else 1) * x p q

def scaleW (u : D) (t : ℂ) (x : P) : P :=
  fun p q => (if q.2 = u then t⁻¹ else 1) * x p q

def midScale (u : D) (t : ℂ) (m : M) : M := fun h j =>
  (if h = u then t else 1) * (if j = u then t⁻¹ else 1) * m h j

def scaleV (u : D) (t : ℂ) (x : P) : P :=
  fun p q => midScale u t (block p.1 q.2 x) q.1 p.2

def shearU (a b : D) (t : ℂ) (x : P) : P := fun p q =>
  x p q + if p.1 = a then t * x (b,p.2) q else 0

def shearW (a b : D) (t : ℂ) (x : P) : P := fun p q =>
  x p q - if q.2 = b then t * x p (q.1,a) else 0

def ad (a b : D) (m : M) : M := fun h j =>
  (if h = a then m b j else 0) - (if j = b then m h a else 0)

def midShear (a b : D) (t : ℂ) (m : M) : M := fun h j =>
  m h j + t * ad a b m h j - t^2 * (if h = a ∧ j = b then m b a else 0)

def shearV (a b : D) (t : ℂ) (x : P) : P :=
  fun p q => midShear a b t (block p.1 q.2 x) q.1 p.2

structure Fixed (E : Plane) : Prop where
  torU : ∀ u t, t ≠ 0 → ∀ x ∈ E, scaleU u t x ∈ E
  torV : ∀ u t, t ≠ 0 → ∀ x ∈ E, scaleV u t x ∈ E
  torW : ∀ u t, t ≠ 0 → ∀ x ∈ E, scaleW u t x ∈ E
  uniU : ∀ a b, a < b → ∀ t x, x ∈ E → shearU a b t x ∈ E
  uniV : ∀ a b, a < b → ∀ t x, x ∈ E → shearV a b t x ∈ E
  uniW : ∀ a b, a < b → ∀ t x, x ∈ E → shearW a b t x ∈ E

theorem block_mem {E : Plane} (f : Fixed E) {x : P} (hx : x ∈ E) (i k : D) :
    block i k x ∈ cell E i k := by
  let y := scaleU i 2 x - x
  have hy : y ∈ E := E.sub_mem (f.torU i 2 (by norm_num) x hx) hx
  change put i k (block i k x) ∈ E
  convert E.sub_mem (f.torW k (2:ℂ)⁻¹ (by norm_num) y hy) hy using 1
  funext ⟨l,j⟩ ⟨h,n⟩
  by_cases hi : l = i <;> by_cases hk : n = k <;>
    simp [put,block,y,scaleU,scaleW,hi,hk,Pi.sub_apply]
  all_goals ring

theorem mem_of_blocks {E : Plane} {x : P} (h : ∀ i k, block i k x ∈ cell E i k) : x ∈ E := by
  have he : (∑ i, ∑ k, put i k (block i k x)) ∈ E :=
    E.sum_mem fun i _ => E.sum_mem fun k _ => h i k
  convert he using 1
  funext ⟨i,j⟩ ⟨h,k⟩
  simp [Finset.sum_apply,put,block,Finset.sum_ite_irrel]

theorem mem_iff_blocks {E : Plane} (f : Fixed E) (x : P) :
    x ∈ E ↔ ∀ i k, block i k x ∈ cell E i k :=
  ⟨fun hx => block_mem f hx, mem_of_blocks⟩

def cellsEquiv {E : Plane} (f : Fixed E) : E ≃ₗ[ℂ] ((p : I) → cell E p.1 p.2) where
  toFun x p := ⟨block p.1 p.2 x.val, block_mem f x.property p.1 p.2⟩
  invFun v := ⟨fun p q => (v (p.1,q.2)).val q.1 p.2, mem_of_blocks fun i k => (v (i,k)).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cell_row_le {E : Plane} (f : Fixed E) {a b : D} (hab : a < b) (k : D) :
    cell E b k ≤ cell E a k := by
  intro m hm
  change put a k m ∈ E
  convert E.sub_mem (f.uniU a b hab 1 (put b k m) hm) hm using 1
  funext p q
  by_cases hp : p.1 = a <;> by_cases hq : q.2 = k <;>
    simp [shearU,putL,put,hp,hq,hab.ne,Pi.sub_apply]

theorem cell_col_le {E : Plane} (f : Fixed E) {a b : D} (hab : a < b) (i : D) :
    cell E i a ≤ cell E i b := by
  intro m hm
  change put i b m ∈ E
  convert E.sub_mem hm (f.uniW a b hab 1 (put i a m) hm) using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = b <;>
    simp [shearW,putL,put,hp,hq,hab.ne',Pi.sub_apply]

theorem midScale_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    (u : D) (t : ℂ) (ht : t ≠ 0) : midScale u t m ∈ cell E i k := by
  change put i k (midScale u t m) ∈ E
  convert f.torV u t ht (put i k m) hm using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = k <;>
    simp [put,scaleV,midScale,block,hp,hq]

theorem midShear_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    {a b : D} (hab : a < b) (t : ℂ) : midShear a b t m ∈ cell E i k := by
  change put i k (midShear a b t m) ∈ E
  convert f.uniV a b hab t (put i k m) hm using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = k <;>
    simp [put,shearV,midShear,ad,block,hp,hq]

theorem ad_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    {a b : D} (hab : a < b) : ad a b m ∈ cell E i k := by
  convert (cell E i k).smul_mem (2:ℂ)⁻¹
    ((cell E i k).sub_mem (midShear_mem f hm hab 1) (midShear_mem f hm hab (-1))) using 1
  funext h j
  simp [midShear,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def unitM (u v : D) : M := fun h j => if h = u ∧ j = v then 1 else 0

theorem root_part_mem {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    {u v : D} (huv : u ≠ v) : m u v • unitM u v ∈ cell E i k := by
  let c := cell E i k
  let y : M := fun h j => if h = u ∧ j ≠ u then m h j else 0
  have hy : y ∈ c := by
    convert c.smul_mem (2/3:ℂ) (c.add_mem
      (c.smul_mem (2:ℂ) (c.sub_mem (midScale_mem f hm u 2 (by norm_num)) hm))
      (c.sub_mem (midScale_mem f hm u (2:ℂ)⁻¹ (by norm_num)) hm)) using 1
    funext h j
    by_cases hh : h = u <;> by_cases hj : j = u <;>
      simp [y,midScale,hh,hj,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;> ring
  convert c.sub_mem (midScale_mem f hy v (2:ℂ)⁻¹ (by norm_num)) hy using 1
  funext h j
  by_cases hh : h = u <;> by_cases hj : j = v <;> by_cases hj' : j = u <;>
    simp_all [y,midScale,unitM,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  all_goals ring

def loc : Fin 6 → I := ![(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]
def idx : D → D → Fin 6 := ![![0,0,1],![2,0,3],![4,5,0]]
def root (r : Fin 6) : M := unitM (loc r).1 (loc r).2

theorem loc_ne : ∀ r : Fin 6, (loc r).1 ≠ (loc r).2 := by decide
theorem idx_loc : ∀ r : Fin 6, idx (loc r).1 (loc r).2 = r := by decide
theorem loc_idx : ∀ h j : D, h ≠ j → loc (idx h j) = (h,j) := by decide

theorem root_required {E : Plane} (f : Fixed E) {i k : D} {m : M} (hm : m ∈ cell E i k)
    (r : Fin 6) (h : m (loc r).1 (loc r).2 ≠ 0) : root r ∈ cell E i k := by
  have ht := (cell E i k).smul_mem (m (loc r).1 (loc r).2)⁻¹ (root_part_mem f hm (loc_ne r))
  simpa [root,smul_smul,h] using ht

end BR.Grid
