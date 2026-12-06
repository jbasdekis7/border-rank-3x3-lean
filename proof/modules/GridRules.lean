import GridFibres
import SCCode

noncomputable section
open scoped BigOperators
namespace BR.Grid

def support (c : Submodule ℂ M) : Finset (Fin 6) := by
  classical
  exact Finset.univ.filter fun r => root r ∈ c

@[simp] theorem mem_support {c : Submodule ℂ M} {r : Fin 6} : r ∈ support c ↔ root r ∈ c := by
  classical
  simp [support]

theorem extra_eq (c : Submodule ℂ M) : extraDim c = Module.finrank ℂ (cartSpace c) + (support c).card := by
  classical
  simp [extraDim,support,Nat.card_eq_fintype_card,Fintype.card_subtype]

structure SimpleRules (c : Submodule ℂ M) : Prop where
  r01 : root 0 ∈ c → root 1 ∈ c
  r12 : root 3 ∈ c → root 1 ∈ c
  r20l : root 4 ∈ c → root 2 ∈ c
  r20r : root 4 ∈ c → root 5 ∈ c
  r10 : root 2 ∈ c → (1,0) ∈ cartSpace c
  r21 : root 5 ∈ c → (0,1) ∈ cartSpace c
  miss01 : root 0 ∉ c → ∀ v ∈ cartSpace c, v.2 = 2*v.1
  miss12 : root 3 ∉ c → ∀ v ∈ cartSpace c, v.1 = 2*v.2

theorem simpleRules {E : Plane} (f : Fixed E) (s : ∀ i k, slice i k ∈ E) (i k : D) :
    SimpleRules (cell E i k) := by
  let c := cell E i k
  constructor
  · intro hr
    convert c.neg_mem (ad_mem f hr (show (1:D) < 2 by decide)) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,loc,unitM]
  · intro hr
    convert ad_mem f hr (show (0:D) < 1 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM]
  · intro hr
    convert ad_mem f hr (show (1:D) < 2 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM]
  · intro hr
    convert c.neg_mem (ad_mem f hr (show (0:D) < 1 by decide)) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,loc,unitM]
  · intro hr
    change cartM (1,0) ∈ c
    convert ad_mem f hr (show (0:D) < 1 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM,cartM,valH]
  · intro hr
    change cartM (0,1) ∈ c
    convert ad_mem f hr (show (1:D) < 2 by decide) using 1
    funext h j
    fin_cases h <;> fin_cases j <;> simp +decide [ad,root,unitM,cartM,valH]
  · intro hr v hv
    change cartM v ∈ cell E i k at hv
    have hz := ((local_iff f s i k _).mp (ad_mem f hv (show (0:D) < 1 by decide))).2 0 hr
    simp +decide [ad,entries,cartM,valH] at hz
    linear_combination hz
  · intro hr v hv
    change cartM v ∈ cell E i k at hv
    have hz := ((local_iff f s i k _).mp (ad_mem f hv (show (1:D) < 2 by decide))).2 3 hr
    simp +decide [ad,entries,cartM,valH] at hz
    linear_combination hz

def dimension (V : Submodule ℂ Cart) : Fin 3 :=
  ⟨Module.finrank ℂ V, by
    have hd := V.finrank_le
    norm_num [Module.finrank_prod] at hd
    omega⟩

theorem top_of_dim_two {V : Submodule ℂ Cart} (hd : (dimension V).val = 2) : V = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  change Module.finrank ℂ V = 2 at hd
  simpa [Module.finrank_prod] using hd

def param (V : Submodule ℂ Cart) : Cart := by
  classical
  exact if hd : Module.finrank ℂ V = 1 then ((finrank_eq_one_iff'.mp hd).choose : V).val else (1,0)

theorem param_nonzero {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) : param V ≠ 0 := by
  classical
  intro h
  simp only [param,dif_pos hd] at h
  apply (finrank_eq_one_iff'.mp hd).choose_spec.1
  apply Subtype.ext
  exact h.trans (by simp)

theorem param_mem {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) : param V ∈ V := by
  classical
  simp only [param,hd,dif_pos]
  exact (finrank_eq_one_iff'.mp hd).choose.property

theorem span_param {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) (v : Cart) :
    v ∈ V ↔ ∃ t : ℂ, t • param V = v := by
  constructor
  · intro hv
    obtain ⟨t,ht⟩ := (finrank_eq_one_iff'.mp hd).choose_spec.2 (⟨v,hv⟩ : V)
    exact ⟨t, by simpa [param,hd] using congrArg Subtype.val ht⟩
  · rintro ⟨t,rfl⟩
    exact V.smul_mem t (param_mem hd)

theorem axis_param {V : Submodule ℂ Cart} (hd : Module.finrank ℂ V = 1) :
    ((1,0) ∈ V → (param V).2 = 0) ∧ ((0,1) ∈ V → (param V).1 = 0) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (span_param hd _).mp h
    have ha : t * (param V).1 = 1 := congrArg Prod.fst ht
    have hb : t * (param V).2 = 0 := congrArg Prod.snd ht
    exact (mul_eq_zero.mp hb).resolve_left (fun e => by simp [e] at ha)
  · intro h
    obtain ⟨t,ht⟩ := (span_param hd _).mp h
    have ha : t * (param V).1 = 0 := congrArg Prod.fst ht
    have hb : t * (param V).2 = 1 := congrArg Prod.snd ht
    exact (mul_eq_zero.mp ha).resolve_left (fun e => by simp [e] at hb)

def shade (p : Cart) := SC.stratumOf p.1 p.2

private theorem ne_first {p : Cart} (hn : p ≠ 0) (hb : p.2 = 0) : p.1 ≠ 0 :=
  fun ha => hn (Prod.ext ha hb)

private theorem ne_second {p : Cart} (hn : p ≠ 0) (ha : p.1 = 0) : p.2 ≠ 0 :=
  fun hb => hn (Prod.ext ha hb)

theorem shade_axis {p : Cart} (hn : p ≠ 0) (h : p.1 = 0 ∨ p.2 = 0) : shade p = 0 := by
  rcases h with ha | hb
  · simp [shade,SC.stratumOf,ha,ne_second hn ha]
  · simp [shade,SC.stratumOf,hb,ne_first hn hb]

theorem shade_01 {p : Cart} (h : p.2 = 2*p.1) : shade p = 1 := by simp [shade,SC.stratumOf,h]

theorem shade_12 {p : Cart} (hn : p ≠ 0) (h : p.1 = 2*p.2) : shade p = 2 := by
  have h' : p.2 ≠ 2*p.1 := by
    intro e
    apply hn
    apply Prod.ext
    · change p.1 = 0
      linear_combination (-1/3:ℂ)*h+(-2/3:ℂ)*e
    · change p.2 = 0
      linear_combination (-2/3:ℂ)*h+(-1/3:ℂ)*e
  unfold shade SC.stratumOf
  rw [if_neg h',if_pos h]

end BR.Grid
