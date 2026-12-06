import BRFlags
import SCCode
import BRFinite

namespace BR.Match

private theorem dim_lt : ∀ p : FG.Cell, FG.diagDim p < 3 := by decide

def code (p : FG.Cell) : SC.Code := ⟨FG.mask p, ⟨FG.diagDim p, dim_lt p⟩, FG.stratum p⟩
def physical (g : FG.Grid) (i k : D) := code (g i k.rev)

private theorem dim_zero (p : FG.Cell) : (code p).dim = 0 ↔ FG.diagDim p = 0 :=
  Fin.ext_iff
private theorem dim_one (p : FG.Cell) : (code p).dim = 1 ↔ FG.diagDim p = 1 :=
  Fin.ext_iff

private theorem rank_eq (p : FG.Cell) (J : Finset D) :
    SC.rankOn (code p) J = FG.projRank p J := by
  by_cases h : J = ∅
  · subst J
    simp [SC.rankOn, FG.projRank]
  have hp := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  have hd := dim_lt p
  by_cases hz : FG.diagDim p = 0
  · simp [SC.rankOn, FG.projRank, dim_zero, h, hz, hp]
  by_cases ho : FG.diagDim p = 1
  · simp [SC.rankOn, FG.projRank, h, ho, code]
    rfl
  have ht : FG.diagDim p = 2 := by omega
  simp [SC.rankOn, FG.projRank, dim_zero, dim_one, h, ht]

private theorem ell_eq (tr : Bool) (p q : FG.Cell) (t : D) :
    SC.ell tr (code p) (code q) t = FG.ell tr p q t := by
  rw [SC.ell, rank_eq]
  rfl

private theorem row_eq (tr : Bool) (p : FG.Cell) (h : D) :
    (SC.rowSet (SC.root tr (code p)) h).card = FG.rowCount tr p h := by
  unfold SC.rowSet FG.rowCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (h ≠ j ∧ FG.has tr p h j = true) ↔ _
  refine ⟨And.right, fun e => ⟨?_, e⟩⟩
  rintro rfl
  cases tr <;> simp [FG.has, FG.root] at e

private theorem active_eq (tr : Bool) (p q : FG.Cell) (t : D) :
    (if SC.active tr (code p) (code q) t then 1 else 0) = FG.eta tr p q t := by
  simp only [SC.active, rank_eq, decide_eq_true_eq]
  rfl

private theorem same (tr : Bool) (p : FG.Cell) : SC.H tr (code p) = FG.H tr p := by
  simp only [SC.H, FG.H, ell_eq, row_eq, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

private theorem either (a b : Bool) :
    (if a || b then 1 else 0) = max (if a then 1 else 0) (if b then 1 else 0) := by
  cases a <;> cases b <;> rfl

private theorem cross (tr : Bool) (p q : FG.Cell) :
    SC.cross tr (code p) (code q) = FG.D tr p q := by
  simp only [SC.cross, FG.D, row_eq, ell_eq, either, active_eq]

private def mkOuter (i : D) : SC.Outer :=
  if i = 0 then ⟨(0,1),by decide⟩ else if i = 1 then ⟨(0,2),by decide⟩ else ⟨(1,2),by decide⟩

private def idxOuter (p : SC.Outer) : D :=
  if p.val.1 = 1 then 2 else if p.val.2 = 1 then 0 else 1

private def outerEquiv : D ≃ SC.Outer where
  toFun := mkOuter
  invFun := idxOuter
  left_inv := by decide
  right_inv := by decide

private theorem sum_outer (f : SC.Outer → Nat) :
    (∑ p : SC.Outer, f p) = f (mkOuter 0) + f (mkOuter 1) + f (mkOuter 2) := by
  rw [← Equiv.sum_comp outerEquiv f, Fin.sum_univ_three]
  rfl

private theorem d_comm (tr : Bool) (p q : FG.Cell) : FG.D tr p q = FG.D tr q p := by
  simp [FG.D, add_comm, mul_comm, max_comm]

private theorem line (tr : Bool) (s : D → FG.Cell) :
    (∑ i, SC.H tr (code (s i))) +
      (∑ p : SC.Outer, SC.cross tr (code (s p.val.1)) (code (s p.val.2))) =
    FG.lineTotal tr (s 0) (s 1) (s 2) := by
  rw [Fin.sum_univ_three, sum_outer]
  simp only [same, cross, FG.lineTotal]
  ac_rfl

theorem countA (g : FG.Grid) : SC.countA (physical g) = FG.total false g := by
  calc
    _ = ∑ k : D, FG.lineTotal false (g 0 k.rev) (g 1 k.rev) (g 2 k.rev) :=
      Finset.sum_congr rfl fun k _ => line false (fun i => g i k.rev)
    _ = _ := by
      simp only [FG.total, Bool.false_eq_true, if_false, Fin.sum_univ_three]
      change FG.lineTotal false (g 0 2) (g 1 2) (g 2 2) +
        FG.lineTotal false (g 0 1) (g 1 1) (g 2 1) + FG.lineTotal false (g 0 0) (g 1 0) (g 2 0) = _
      omega

private theorem line_rev (tr : Bool) (p q r : FG.Cell) :
    FG.lineTotal tr r q p = FG.lineTotal tr p q r := by
  unfold FG.lineTotal
  rw [d_comm tr r q, d_comm tr r p, d_comm tr q p]
  omega

theorem countB (g : FG.Grid) : SC.countB (physical g) = FG.total true g :=
  Finset.sum_congr rfl fun i _ => (line true (fun k => g i k.rev)).trans
    (line_rev true (g i 0) (g i 1) (g i 2))

private theorem flags_eq (f : Fin 8) (i k : D) :
    flags f i k = FG.flags (FG.candidate f i k.rev) := by
  rw [FG.candidate_flags, show k.rev.val = 2 - k.val by fin_cases k <;> rfl]
  rfl

private theorem root_bit : ∀ (p : FG.Cell) (h j : D), h ≠ j →
    (FG.flags p).testBit (3*h.val+j.val) = FG.root p h j := by decide

private theorem diag_bit : ∀ (p : FG.Cell) (j : Fin 2),
    (FG.flags p).testBit (9 + j.val) = true →
    FG.diagDim p = 0 ∨ (FG.diagDim p = 1 ∧
      FG.stratum p = (if j.val = 0 then 1 else 2)) := by decide

private theorem diag_eq (a b : ℂ) (j : Fin 2)
    (hs : SC.stratumOf a b = (if j.val = 0 then 1 else 2)) :
    SC.hval a b j.castSucc = SC.hval a b j.succ := by
  classical
  fin_cases j <;> dsimp [SC.stratumOf, SC.hval] at *
  · split_ifs at hs with h h' h'' <;> first | contradiction | linear_combination -h
  · split_ifs at hs with h h' h'' <;> first | contradiction | linear_combination -h'

theorem realizes {f : Fin 8} {a b : D → D → ℂ}
    (hv : ∀ i k, SC.Valid (physical (FG.candidate f) i k) (a i k) (b i k)) :
    Realizes (SC.gridPlane (fun i k => SC.codeCell (physical (FG.candidate f) i k)
      (a i k) (b i k))) f := by
  intro w hw
  constructor
  · intro i k j h hne hm
    rw [flags_eq, root_bit _ _ _ hne.symm] at hm
    exact (hw i k).2 h j hne.symm hm
  · intro i k j hm
    let p := FG.candidate f i k.rev
    rw [flags_eq] at hm
    have hd := (hw i k).1
    change (fun h => w (i,h) (h,k)) ∈ (SC.codeCell (code p) (a i k) (b i k)).diag at hd
    rcases diag_bit p j hm with hz | ⟨ho,hs⟩
    · rw [SC.codeCell, if_pos ((dim_zero p).mpr hz)] at hd
      obtain ⟨z,hz'⟩ := hd
      exact (congrFun hz' j.castSucc).symm.trans (congrFun hz' j.succ)
    · have ho' := (dim_one p).mpr ho
      have hz' : (code p).dim ≠ 0 := by rw [ho']; decide
      rw [SC.codeCell, if_neg hz', if_pos ho'] at hd
      obtain ⟨z,he⟩ := hd
      have hs' := (hv i k ho').2
      have v := diag_eq (a i k) (b i k) j (hs'.symm.trans hs)
      refine (congrFun he j.castSucc).symm.trans (Eq.trans ?_ (congrFun he j.succ))
      change z.1 + z.2 * SC.hval _ _ _ = z.1 + z.2 * SC.hval _ _ _
      rw [v]

end BR.Match
