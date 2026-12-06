import BRFiniteEnum
import BRFlags

namespace BR.FG

private def localWord (tr : Bool) (c : Cell) : Nat :=
  let w : Nat × Nat := match c.val with
    | 0 => (0,0)
    | 1 => (0x800000020,0x800000020)
    | 2 => (0x1800001040,0x1800000c20)
    | 3 => (0x3000049860,0x2000029041)
    | 4 => (0x1800300020,0x1800400040)
    | 5 => (0x200a400041,0x3012600060)
    | 6 => (0x2980401040,0x2980401040)
    | 7 | 16 => (0x39c0501460,0x39c0501460)
    | 8 => (0x5000601c81,0x5000701881)
    | 9 => (0x5000601460,0x4800601460)
    | 10 => (0x6800000081,0x60000000a2)
    | 11 => (0x4800501860,0x5000501860)
    | 12 => (0x60000000a2,0x6800000081)
    | 13 => (0x7800000002,0x7800000002)
    | 14 => (0x39cc501461,0x4212601460)
    | _ => (0x4200549860,0x39c0531461)
  if tr then w.2 else w.1

private def digit (tr : Bool) (c : Cell) (i : Nat) : Nat := (localWord tr c >>> (5*i)) % 32

private def coexist (c d : Cell) : Bool := fits d c && size c + size d ≤ 7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem digits_ok : (∀ (tr : Bool) (p : Cell), digit tr p 7 = H tr p) ∧
    ∀ (tr : Bool) (p q : Cell), coexist p q = true → digit tr p q.val = D tr p q := by
  decide +kernel

private def pairDigit (tr : Bool) (p q : Cell) : Nat :=
  if coexist p q then digit tr p q.val else D tr p q

private theorem pairDigit_eq (tr : Bool) (p q : Cell) : pairDigit tr p q = D tr p q := by
  unfold pairDigit
  split
  · exact digits_ok.2 _ _ _ ‹_›
  · rfl

private def lineDigits (tr : Bool) (p q r : Cell) : Nat :=
  digit tr p 7 + digit tr q 7 + digit tr r 7 + pairDigit tr p q + pairDigit tr p r + pairDigit tr q r

private def boardTotal (tr : Bool) (b : Board) : Nat :=
  let g := asGrid b
  let L := fun u => if tr then lineDigits tr (g u 0) (g u 1) (g u 2)
                          else lineDigits tr (g 0 u) (g 1 u) (g 2 u)
  L 0 + L 1 + L 2

private theorem boardTotal_eq (tr : Bool) (b : Board) : boardTotal tr b = total tr (asGrid b) := by
  simp only [boardTotal, total, Fin.sum_univ_three, lineDigits, lineTotal, digits_ok.1, pairDigit_eq]

private def boardPass (b : Board) : Bool := 16 ≤ boardTotal false b && 16 ≤ boardTotal true b

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem passed_boards : boards.filter boardPass = candidates := by decide +kernel

theorem filter_eq : boards.filter passes = candidates := by
  calc
    _ = boards.filter boardPass := List.filter_congr fun b _ => by
      unfold passes boardPass
      rw [boardTotal_eq,boardTotal_eq]
    _ = _ := passed_boards

theorem classify (g : Grid) (hg : Admissible g)
    (ha : 16 ≤ total false g) (hb : 16 ≤ total true g) : ∃ f : Fin 8, g = candidate f := by
  have passed : passes (pack g) = true := by simp [passes, unpack, ha, hb]
  have hm := List.mem_filter.mpr ⟨covered g hg, passed⟩
  rw [filter_eq] at hm
  obtain ⟨f, _, hf⟩ := List.mem_map.mp hm
  exact ⟨f, (unpack g).symm.trans (congrArg asGrid hf.symm)⟩

theorem physical_flags (f : Fin 8) (i k : Fin 3) :
    flags (candidate f i k.rev) = BR.flags f i k := by
  rw [candidate_flags, show k.rev.val = 2 - k.val by fin_cases k <;> rfl]
  rfl

theorem classify_flags (g : Grid) (hg : Admissible g)
    (ha : 16 ≤ total false g) (hb : 16 ≤ total true g) :
    ∃ f : Fin 8, g = candidate f ∧ ∀ i k : Fin 3, flags (g i k.rev) = BR.flags f i k := by
  obtain ⟨f, rfl⟩ := classify g hg ha hb
  exact ⟨f, rfl, physical_flags f⟩

end BR.FG
