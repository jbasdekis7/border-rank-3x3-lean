import BRFinite

namespace BR.Grid

def DiscreteRules (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) : Prop :=
  d.val + R.card ≤ 7 ∧
  (0 ∈ R → 1 ∈ R) ∧ (3 ∈ R → 1 ∈ R) ∧
  (4 ∈ R → 2 ∈ R ∧ 5 ∈ R) ∧
  (2 ∈ R → d.val ≠ 0 ∧ (d.val = 1 → s = 0)) ∧
  (5 ∈ R → d.val ≠ 0 ∧ (d.val = 1 → s = 0)) ∧
  (2 ∈ R → 5 ∈ R → d.val = 2) ∧
  (0 ∉ R → d.val ≠ 2 ∧ (d.val = 1 → s = 1)) ∧
  (3 ∉ R → d.val ≠ 2 ∧ (d.val = 1 → s = 2))

def TableMatch (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) (q : FG.Cell) : Prop :=
  (∀ r : Fin 6, (FG.mask q).testBit r.val = true ↔ r ∈ R) ∧
  FG.diagDim q = d.val ∧ (d.val = 1 → FG.stratum q = s) ∧ FG.size q = d.val + R.card

instance rulesDec (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) : Decidable (DiscreteRules R d s) := by
  unfold DiscreteRules
  infer_instance

instance matchDec (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4) (q : FG.Cell) :
    Decidable (TableMatch R d s q) := by
  unfold TableMatch
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem finite_table : ∀ (R : Finset (Fin 6)) (d : Fin 3) (s : Fin 4),
    DiscreteRules R d s → ∃ q : FG.Cell, TableMatch R d s q := by
  decide +kernel

theorem fits_of_rules : ∀ (a b : FG.Cell),
    (∀ r : Fin 6, (FG.mask a).testBit r.val = true → (FG.mask b).testBit r.val = true) →
    FG.diagDim a ≤ FG.diagDim b →
    (FG.diagDim a = 1 → FG.diagDim b = 1 → FG.stratum a = FG.stratum b) →
    FG.fits a b = true := by decide +kernel

end BR.Grid
