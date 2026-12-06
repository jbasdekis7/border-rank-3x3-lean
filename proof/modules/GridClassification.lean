import GridLocal

noncomputable section
namespace BR.Grid

theorem cell_le {E : Plane} (f : Fixed E) {a i k b : D} (ha : a ≤ i) (hb : k ≤ b) :
    cell E i k ≤ cell E a b := by
  have h1 : cell E i k ≤ cell E a k := by
    rcases ha.eq_or_lt with e | h
    · rw [e]
    · exact cell_row_le f h k
  apply h1.trans
  rcases hb.eq_or_lt with e | h
  · rw [e]
  · exact cell_col_le f h a

theorem forced_bits : ∀ q : FG.Cell,
    (FG.base q = 3 → (FG.mask q).testBit 3 = false) ∧
    (FG.base q = 5 → (FG.mask q).testBit 0 = false) ∧
    (FG.base q = 9 → FG.diagDim q = 1 ∧ (FG.mask q).testBit 2 = true) ∧
    (FG.base q = 11 → FG.diagDim q = 1 ∧ (FG.mask q).testBit 5 = true) ∧
    (FG.base q = 3 ∨ FG.base q = 5 → FG.diagDim q = 1) := by decide

def Forced (q : FG.Cell) (p : Cart) : Prop :=
  (FG.base q = 3 → p.1 = 2*p.2) ∧ (FG.base q = 5 → p.2 = 2*p.1) ∧
  (FG.base q = 9 → p.2 = 0) ∧ (FG.base q = 11 → p.1 = 0)

theorem forced {c : Submodule ℂ M} {q : FG.Cell} (u : SimpleRules c) (h : Matches c q) :
    Forced q (param (cartSpace c)) := by
  obtain ⟨m3,m5,m9,m11,md⟩ := forced_bits q
  have present (r : Fin 6) (hr : (FG.mask q).testBit r.val = true) : root r ∈ c :=
    mem_support.mp ((h.1 r).mp hr)
  have absent (r : Fin 6) (hr : (FG.mask q).testBit r.val = false) : root r ∉ c := by
    intro e
    simp [((h.1 r).mpr (mem_support.mpr e))] at hr
  refine ⟨fun e => u.miss12 (absent 3 (m3 e)) _ (param_mem (h.2.1.symm.trans (md (.inl e)))),
    fun e => u.miss01 (absent 0 (m5 e)) _ (param_mem (h.2.1.symm.trans (md (.inr e)))), ?_,?_⟩
  · intro e
    exact (axis_param (h.2.1.symm.trans (m9 e).1)).1 (u.r10 (present 2 (m9 e).2))
  · intro e
    exact (axis_param (h.2.1.symm.trans (m11 e).1)).2 (u.r21 (present 5 (m11 e).2))

structure Model (E : Plane) where
  grid : FG.Grid
  point : D → D → Cart
  admissible : FG.Admissible grid
  valid : ∀ i k, SC.Valid (Match.physical grid i k) (point i k).1 (point i k).2
  plane_eq : E = SC.gridPlane (fun i k =>
    SC.codeCell (Match.physical grid i k) (point i k).1 (point i k).2)
  fixed_lines : ∀ i k, Forced (grid i k.rev) (point i k)
  common : ∀ i k a b, a ≤ i → k ≤ b → FG.diagDim (grid i k.rev) = 1 →
    FG.diagDim (grid a b.rev) = 1 → point i k = point a b

theorem necessary {E : Plane} (f : Fixed E) (h : GoodPair E) : Nonempty (Model E) := by
  classical
  choose q H using exists_match f h
  let g : FG.Grid := fun i s => q i s.rev
  let pts : D → D → Cart := fun i k => param (cartSpace (cell E i k))
  have hm (i k : D) : Matches (cell E i k) (g i k.rev) := by simpa [g] using H i k
  refine ⟨⟨g,pts,?_,fun i k => match_valid (hm i k),?_,fun i k => forced (simpleRules f h.2.1 i k) (hm i k),?_⟩⟩
  · refine ⟨?_,?_,?_⟩
    · calc
        (∑ i, ∑ s, FG.size (g i s)) = ∑ i, ∑ s : D, extraDim (cell E i s.rev) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro s _
          exact (H i s.rev).2.2.2.trans (extra_eq _).symm
        _ = ∑ i, ∑ k, extraDim (cell E i k) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Equiv.sum_comp Fin.revPerm (fun k => extraDim (cell E i k))
        _ = 7 := sum_seven f h
    · intro i s
      apply match_fits (H i.succ s.rev) (H i.castSucc s.rev)
      exact cell_row_le f Fin.castSucc_lt_succ s.rev
    · intro i s
      apply match_fits (H i s.succ.rev) (H i s.castSucc.rev)
      exact cell_col_le f (Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ) i
  · ext x
    change x ∈ E ↔ ∀ i k, SC.member (SC.codeCell (Match.physical g i k) (pts i k).1 (pts i k).2) (block i k x)
    rw [mem_iff_blocks f]
    exact forall_congr' fun i => forall_congr' fun k => local_member f h i k (hm i k) _
  · intro i k a b hi hk h1 h2
    exact param_eq_of_le (cell_le f hi hk) ((hm i k).2.1.symm.trans h1) ((hm a b).2.1.symm.trans h2)

theorem classify {E : Plane} (f : Fixed E) (h : GoodPair E) :
    ∃ (g : FG.Grid) (a b : D → D → ℂ), FG.Admissible g ∧
      (∀ i k, SC.Valid (Match.physical g i k) (a i k) (b i k)) ∧
      E = SC.gridPlane (fun i k => SC.codeCell (Match.physical g i k) (a i k) (b i k)) := by
  obtain ⟨v⟩ := necessary f h
  exact ⟨v.grid,fun i k => (v.point i k).1,fun i k => (v.point i k).2,v.admissible,v.valid,v.plane_eq⟩

end BR.Grid
