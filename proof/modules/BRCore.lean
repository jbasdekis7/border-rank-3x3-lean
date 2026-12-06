import OMAStatements.S_aist_border_rank_3x3_matrix_multiplication

namespace BR

abbrev D := Fin 3
abbrev I := D × D
abbrev P := I → I → ℂ
abbrev T := I → I → I → ℂ
abbrev Plane := Submodule ℂ P

def slice (i k : D) : P := fun p q =>
  if p.1 = i ∧ q.2 = k ∧ p.2 = q.1 then 1 else 0

def prolongA (E : Plane) : Submodule ℂ T where
  carrier := {v | (∀ r, (fun p q => v p q r) ∈ E) ∧ ∀ p q r, v p q r = v r q p}
  zero_mem' := ⟨fun _ => E.zero_mem, fun _ _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨fun r => E.add_mem (hf.1 r) (hg.1 r),
    fun p q r => congrArg₂ (· + ·) (hf.2 p q r) (hg.2 p q r)⟩
  smul_mem' := fun t _ hf => ⟨fun r => E.smul_mem t (hf.1 r),
    fun p q r => congrArg (t * ·) (hf.2 p q r)⟩

def prolongB (E : Plane) : Submodule ℂ T where
  carrier := {v | (∀ r, (fun p q => v p q r) ∈ E) ∧ ∀ p q r, v p q r = v p r q}
  zero_mem' := ⟨fun _ => E.zero_mem, fun _ _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨fun r => E.add_mem (hf.1 r) (hg.1 r),
    fun p q r => congrArg₂ (· + ·) (hf.2 p q r) (hg.2 p q r)⟩
  smul_mem' := fun t _ hf => ⟨fun r => E.smul_mem t (hf.1 r),
    fun p q r => congrArg (t * ·) (hf.2 p q r)⟩

def joint (X Y Z : Plane) : Submodule ℂ T where
  carrier := {v | (∀ r, (fun p q => v p q r) ∈ X) ∧ (∀ p, (fun q r => v p q r) ∈ Y) ∧
    (∀ q, (fun r p => v p q r) ∈ Z)}
  zero_mem' := ⟨fun _ => X.zero_mem, fun _ => Y.zero_mem, fun _ => Z.zero_mem⟩
  add_mem' := fun hf hg => ⟨fun r => X.add_mem (hf.1 r) (hg.1 r),
    fun p => Y.add_mem (hf.2.1 p) (hg.2.1 p), fun q => Z.add_mem (hf.2.2 q) (hg.2.2 q)⟩
  smul_mem' := fun t _ hf => ⟨fun r => X.smul_mem t (hf.1 r),
    fun p => Y.smul_mem t (hf.2.1 p), fun q => Z.smul_mem t (hf.2.2 q)⟩

def GoodPair (E : Plane) : Prop :=
  Module.finrank ℂ E = 16 ∧ (∀ i k, slice i k ∈ E) ∧
    16 ≤ Module.finrank ℂ (prolongA E) ∧ 16 ≤ Module.finrank ℂ (prolongB E)

structure Triple where
  ab : Plane
  bc : Plane
  ca : Plane

def Feasible (e : Triple) : Prop :=
  GoodPair e.ab ∧ GoodPair e.bc ∧ GoodPair e.ca ∧ 16 ≤ Module.finrank ℂ (joint e.ab e.bc e.ca)

end BR
