import GridRules
import GridTable
import BRMatch

noncomputable section
namespace BR.Grid

theorem discrete_rules {c : Submodule ℂ M} (u : SimpleRules c) (bound : extraDim c ≤ 7) :
    DiscreteRules (support c) (dimension (cartSpace c)) (shade (param (cartSpace c))) := by
  let V := cartSpace c
  have nonzero_dim {w : Cart} (hw : w ∈ V) (hn : w ≠ 0) : Module.finrank ℂ V ≠ 0 := by
    intro he
    exact hn (by simpa [Submodule.finrank_eq_zero.mp he] using hw)
  refine ⟨by simpa [dimension,extra_eq] using bound,
    fun h => mem_support.mpr (u.r01 (mem_support.mp h)),
    fun h => mem_support.mpr (u.r12 (mem_support.mp h)),
    fun h => ⟨mem_support.mpr (u.r20l (mem_support.mp h)), mem_support.mpr (u.r20r (mem_support.mp h))⟩,
    ?_,?_,?_,?_,?_⟩
  · intro h
    have hu : (1,0) ∈ V := u.r10 (mem_support.mp h)
    exact ⟨nonzero_dim hu (by simp), fun hd => shade_axis (param_nonzero hd) (.inr ((axis_param hd).1 hu))⟩
  · intro h
    have hu : (0,1) ∈ V := u.r21 (mem_support.mp h)
    exact ⟨nonzero_dim hu (by simp), fun hd => shade_axis (param_nonzero hd) (.inl ((axis_param hd).2 hu))⟩
  · intro hx hy
    have htop : V = ⊤ := by
      apply top_unique
      intro w _
      have he : w = w.1 • (1,0) + w.2 • ((0,1):Cart) := by ext <;> simp
      rw [he]
      exact V.add_mem (V.smul_mem _ (u.r10 (mem_support.mp hx))) (V.smul_mem _ (u.r21 (mem_support.mp hy)))
    change Module.finrank ℂ V = 2
    rw [htop,finrank_top,Module.finrank_prod,Module.finrank_self]
  · intro h
    have hu := u.miss01 (fun hr => h (mem_support.mpr hr))
    refine ⟨?_,fun hd => shade_01 (hu (param V) (param_mem hd))⟩
    intro hd
    have he := hu (1,0) (by rw [top_of_dim_two hd]; trivial)
    norm_num at he
  · intro h
    have hu := u.miss12 (fun hr => h (mem_support.mpr hr))
    refine ⟨?_,fun hd => shade_12 (param_nonzero hd) (hu (param V) (param_mem hd))⟩
    intro hd
    have he := hu (0,1) (by rw [top_of_dim_two hd]; trivial)
    norm_num at he

abbrev Matches (c : Submodule ℂ M) (q : FG.Cell) :=
  TableMatch (support c) (dimension (cartSpace c)) (shade (param (cartSpace c))) q

theorem exists_match {E : Plane} (f : Fixed E) (h : GoodPair E) (i k : D) :
    ∃ q : FG.Cell, Matches (cell E i k) q :=
  finite_table _ _ _ (discrete_rules (simpleRules f h.2.1 i k) (extra_le_seven f h i k))

theorem cart_mono {x y : Submodule ℂ M} (h : x ≤ y) : cartSpace x ≤ cartSpace y :=
  fun _ hv => h hv

theorem param_eq_of_le {x y : Submodule ℂ M} (h : x ≤ y)
    (hx : Module.finrank ℂ (cartSpace x) = 1) (hy : Module.finrank ℂ (cartSpace y) = 1) :
    param (cartSpace x) = param (cartSpace y) :=
  congrArg param (Submodule.eq_of_le_of_finrank_eq (cart_mono h) (hx.trans hy.symm))

theorem match_fits {x y : Submodule ℂ M} {a b : FG.Cell} (hx : Matches x a) (hy : Matches y b)
    (h : x ≤ y) : FG.fits a b = true := by
  apply fits_of_rules
  · intro r hr
    exact (hy.1 r).mpr (mem_support.mpr (h (mem_support.mp ((hx.1 r).mp hr))))
  · rw [hx.2.1,hy.2.1]
    exact Submodule.finrank_mono (cart_mono h)
  · intro h1 h2
    have h1' := hx.2.1.symm.trans h1
    have h2' := hy.2.1.symm.trans h2
    rw [hx.2.2.1 h1',hy.2.2.1 h2',param_eq_of_le h h1' h2']

theorem match_valid {c : Submodule ℂ M} {q : FG.Cell} (h : Matches c q) :
    SC.Valid (Match.code q) (param (cartSpace c)).1 (param (cartSpace c)).2 := by
  intro hd
  have h1 : (dimension (cartSpace c)).val = 1 := h.2.1.symm.trans (congrArg Fin.val hd)
  exact ⟨param_nonzero h1,h.2.2.1 h1⟩

theorem diag_decomp (m : M) (j : D) : m j j = mean m + valH (coeffs m) j := by
  fin_cases j <;> simp +decide [mean,coeffs,valH]
  all_goals ring

theorem coeffs_unique {m : M} (v : Cart) (t : ℂ) (h : ∀ j, m j j = t + valH v j) :
    coeffs m = v := by
  apply Prod.ext <;> simp +decide [coeffs,mean,h,valH] <;> ring

@[simp] theorem valH_zero (j : D) : valH 0 j = 0 := by simp [valH]

theorem valH_smul (a : ℂ) (v : Cart) (j : D) : valH (a • v) j = a * valH v j := by
  simp [valH,smul_eq_mul]
  split_ifs <;> ring

theorem diag_iff (V : Submodule ℂ Cart) (p : SC.Code) (hd : p.dim.val = Module.finrank ℂ V)
    (m : M) : coeffs m ∈ V ↔
    (fun h => m h h) ∈ (SC.codeCell p (param V).1 (param V).2).diag := by
  classical
  by_cases h0 : p.dim = 0
  · have hz : Module.finrank ℂ V = 0 := hd.symm.trans (congrArg Fin.val h0)
    simp only [SC.codeCell,h0,if_true]
    constructor
    · intro hm
      have hv : coeffs m = 0 := by simpa [Submodule.finrank_eq_zero.mp hz] using hm
      refine ⟨mean m, funext fun j => ?_⟩
      simpa [hv,SC.constantMap] using (diag_decomp m j).symm
    · rintro ⟨t,ht⟩
      have he := coeffs_unique (m:=m) 0 t (fun j => by simpa [SC.constantMap] using (congrFun ht j).symm)
      rw [he]
      exact V.zero_mem
  · by_cases h1 : p.dim = 1
    · have hz : Module.finrank ℂ V = 1 := hd.symm.trans (congrArg Fin.val h1)
      simp only [SC.codeCell,h1,if_true]
      rw [span_param hz]
      constructor
      · rintro ⟨t,ht⟩
        refine ⟨(mean m,t), funext fun j => ?_⟩
        change mean m + t * valH (param V) j = m j j
        rw [← valH_smul,ht,← diag_decomp]
      · rintro ⟨⟨s,t⟩,ht⟩
        refine ⟨t,(coeffs_unique _ s (fun j => ?_)).symm⟩
        rw [valH_smul]
        exact (congrFun ht j).symm
    · have hn0 : p.dim.val ≠ 0 := fun e => h0 (Fin.ext e)
      have hn1 : p.dim.val ≠ 1 := fun e => h1 (Fin.ext e)
      have h2 : (dimension V).val = 2 := by
        change Module.finrank ℂ V = 2
        have := p.dim.isLt
        omega
      simp [SC.codeCell,h0,h1,top_of_dim_two h2]

theorem bit_idx {h j : D} (hd : h ≠ j) (m : Nat) :
    SC.bit m h j = m.testBit (idx h j).val := by
  have he : ∀ h j : D, h ≠ j → 2*h.val + (if j < h then j.val else j.val-1) = (idx h j).val := by decide
  simp [SC.bit,hd,he _ _ hd]

theorem local_member {E : Plane} (f : Fixed E) (g : GoodPair E) (i k : D) {q : FG.Cell}
    (h : Matches (cell E i k) q) (m : M) :
    m ∈ cell E i k ↔ SC.member
      (SC.codeCell (Match.code q) (param (cartSpace (cell E i k))).1 (param (cartSpace (cell E i k))).2) m := by
  rw [local_iff f g.2.1]
  unfold SC.member
  rw [← diag_iff _ _ h.2.1]
  apply and_congr_right
  intro _
  constructor
  · intro hz a b hab hm
    change SC.bit (FG.mask q) a b = false at hm
    rw [bit_idx hab] at hm
    have he := hz (idx a b) (fun hr => by simp [((h.1 (idx a b)).mpr (mem_support.mpr hr))] at hm)
    simpa [entries,loc_idx _ _ hab] using he
  · intro hz r hr
    apply hz _ _ (loc_ne r)
    change SC.bit (FG.mask q) _ _ = false
    rw [bit_idx (loc_ne r),idx_loc]
    exact Bool.eq_false_iff.mpr (fun e => hr (mem_support.mp ((h.1 r).mp e)))

end BR.Grid
