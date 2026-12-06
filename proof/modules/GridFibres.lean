import GridWeights

noncomputable section
open scoped BigOperators
namespace BR.Grid

def oneM : M := fun h j => if h = j then 1 else 0
def valH (v : Cart) (j : D) : ℂ := if j = 0 then v.1 else if j = 1 then v.2-v.1 else -v.2
def cartM (v : Cart) : M := fun h j => if h = j then valH v h else 0

def cartL : Cart →ₗ[ℂ] M where
  toFun := cartM
  map_add' x y := by
    funext h j
    by_cases q : h = j <;> simp [cartM,q,valH]
    split_ifs <;> ring
  map_smul' t x := by
    funext h j
    by_cases q : h = j <;> simp [cartM,q,valH,smul_eq_mul]
    split_ifs <;> ring

def cartSpace (c : Submodule ℂ M) : Submodule ℂ Cart := c.comap cartL
def mean (m : M) : ℂ := (m 0 0 + m 1 1 + m 2 2)/3
def coeffs (m : M) : Cart := (m 0 0 - mean m, mean m - m 2 2)
def entries (m : M) (r : Fin 6) : ℂ := m (loc r).1 (loc r).2
def rootSum (m : M) : M := ∑ r, entries m r • root r

theorem expand (m : M) : m = mean m • oneM + cartM (coeffs m) + rootSum m := by
  funext h j
  fin_cases h <;> fin_cases j <;>
    simp +decide [mean,coeffs,cartM,valH,oneM,rootSum,entries,root,loc,unitM,
      Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul]
  all_goals first | rfl | ring

theorem one_mem {E : Plane} (s : ∀ i k, slice i k ∈ E) (i k : D) : oneM ∈ cell E i k := by
  change put i k oneM ∈ E
  convert s i k using 1
  funext p q
  by_cases hp : p.1 = i <;> by_cases hq : q.2 = k <;>
    simp [put,oneM,slice,hp,hq,eq_comm]

theorem local_iff {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) (m : M) :
    m ∈ cell E i k ↔ coeffs m ∈ cartSpace (cell E i k) ∧
      ∀ r, root r ∉ cell E i k → entries m r = 0 := by
  let c := cell E i k
  constructor
  · intro hm
    have hr : rootSum m ∈ c := c.sum_mem fun r _ => root_part_mem f hm (loc_ne r)
    have hd : cartM (coeffs m) = m - rootSum m - mean m • oneM := by
      apply eq_sub_of_add_eq
      apply eq_sub_of_add_eq
      rw [add_comm (cartM _)]
      exact (expand m).symm
    refine ⟨?_,fun r h => Classical.byContradiction fun hn => h (root_required f hm r hn)⟩
    change cartM (coeffs m) ∈ c
    rw [hd]
    exact c.sub_mem (c.sub_mem hm hr) (c.smul_mem _ (one_mem s _ _))
  · rintro ⟨hd,hz⟩
    have hr : rootSum m ∈ c := by
      apply c.sum_mem
      intro r _
      by_cases h : root r ∈ c
      · exact c.smul_mem _ h
      · simp [hz r h]
    rw [expand m]
    exact c.add_mem (c.add_mem (c.smul_mem _ (one_mem s _ _)) hd) hr

def synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) : M :=
  fun h j => if h = j then t + valH v h else w (idx h j)

theorem mean_synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) : mean (synth t v w) = t := by
  simp +decide [mean,synth,valH]
  ring

theorem coeffs_synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) : coeffs (synth t v w) = v := by
  apply Prod.ext <;> simp [coeffs,mean_synth,synth,valH]

theorem entries_synth (t : ℂ) (v : Cart) (w : Fin 6 → ℂ) (r : Fin 6) :
    entries (synth t v w) r = w r := by simp [entries,synth,loc_ne,idx_loc]

theorem synth_extract (m : M) : synth (mean m) (coeffs m) (entries m) = m := by
  funext h j
  fin_cases h <;> fin_cases j <;> simp +decide [synth,mean,coeffs,entries,idx,loc,valH]
  all_goals first | rfl | ring

abbrev Roots (c : Submodule ℂ M) := {r : Fin 6 // root r ∈ c}

def fill (c : Submodule ℂ M) (w : Roots c → ℂ) (r : Fin 6) : ℂ := by
  classical
  exact if h : root r ∈ c then w ⟨r,h⟩ else 0

def fiberEquiv {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) :
    (cell E i k) ≃ₗ[ℂ] ℂ × cartSpace (cell E i k) × (Roots (cell E i k) → ℂ) where
  toFun x := (mean x, ⟨coeffs x, ((local_iff f s i k x).mp x.property).1⟩,
    fun r => entries x r.val)
  invFun z := ⟨synth z.1 z.2.1 (fill _ z.2.2), by
    apply (local_iff f s i k _).mpr
    refine ⟨by rw [coeffs_synth]; exact z.2.1.property, ?_⟩
    intro r hr
    simp [entries_synth,fill,hr]⟩
  left_inv x := by
    apply Subtype.ext
    change synth (mean x) (coeffs x) (fill _ (fun r => entries x r.val)) = x.val
    refine Eq.trans (congrArg (synth (mean x) (coeffs x)) ?_) (synth_extract x.val)
    funext r
    by_cases hr : root r ∈ cell E i k
    · simp [fill,hr]
    · simp [fill,hr,((local_iff f s i k x).mp x.property).2 r hr]
  right_inv z := by
    apply Prod.ext
    · exact mean_synth z.1 z.2.1 (fill (cell E i k) z.2.2)
    · apply Prod.ext
      · exact Subtype.ext (coeffs_synth z.1 z.2.1 (fill (cell E i k) z.2.2))
      · funext r
        exact (entries_synth z.1 z.2.1 (fill (cell E i k) z.2.2) r.val).trans (by simp [fill,r.property])
  map_add' x y := by
    apply Prod.ext
    · change mean (x.val + y.val) = mean x + mean y
      simp [mean]; ring
    · apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> simp [coeffs,mean] <;> ring
      · rfl
  map_smul' t x := by
    apply Prod.ext
    · change mean (t • x.val) = t * mean x
      simp [mean,smul_eq_mul]; ring
    · apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext <;> simp [coeffs,mean,smul_eq_mul] <;> ring
      · rfl

def extraDim (c : Submodule ℂ M) : ℕ := Module.finrank ℂ (cartSpace c) + Nat.card (Roots c)

theorem cell_finrank {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) :
    Module.finrank ℂ (cell E i k) = 1 + extraDim (cell E i k) := by
  classical
  rw [(fiberEquiv f s i k).finrank_eq]
  simp [extraDim,Module.finrank_prod,Nat.card_eq_fintype_card]

theorem sum_seven {E : Plane} (f : Fixed E) (g : GoodPair E) :
    ∑ i, ∑ k, extraDim (cell E i k) = 7 := by
  have hd := (cellsEquiv f).finrank_eq
  rw [g.1,Module.finrank_pi_fintype,Fintype.sum_prod_type] at hd
  simp only [cell_finrank f g.2.1,Finset.sum_add_distrib] at hd
  simp at hd
  omega

theorem extra_le_seven {E : Plane} (f : Fixed E) (g : GoodPair E) (i k : D) :
    extraDim (cell E i k) ≤ 7 := by
  rw [← sum_seven f g]
  calc
    _ ≤ ∑ t, extraDim (cell E i t) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ ≤ _ := Finset.single_le_sum (f := fun u => ∑ t, extraDim (cell E u t))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

end BR.Grid
