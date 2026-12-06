import BRCore

namespace BR.SC

structure Code where
  mask : Nat
  dim : Fin 3
  stratum : Fin 4
  deriving DecidableEq

def bit (m : Nat) (h j : D) : Bool :=
  h != j && m.testBit (2 * h.val + if j < h then j.val else j.val - 1)

def root (rev : Bool) (p : Code) (h j : D) : Bool :=
  if rev then bit p.mask j h else bit p.mask h j

def color (s : Fin 4) (j : D) : D :=
  if s = 1 ∧ j = 1 then 0 else if s = 2 ∧ j = 2 then 1 else
    if s = 3 ∧ j = 2 then 0 else j

def rankOn (p : Code) (J : Finset D) : Nat :=
  if p.dim = 0 then min 1 J.card else if p.dim = 1 then min 2 (J.image (color p.stratum)).card
  else J.card

def rowSet (r : D → D → Bool) (h : D) : Finset D :=
  Finset.univ.filter fun j => h ≠ j ∧ r h j = true

def absent (r : D → D → Bool) (t : D) : Finset D :=
  Finset.univ.filter fun h => h ≠ t ∧ r h t = false

def ell (rev : Bool) (p q : Code) (t : D) : Nat :=
  1 + p.dim.val - rankOn p (absent (root rev q) t)

def active (rev : Bool) (p q : Code) (t : D) : Bool :=
  let J := absent (root rev q) t
  decide (rankOn p J < rankOn p (insert t J))

def H (rev : Bool) (p : Code) : Nat :=
  (∑ h, ((rowSet (root rev p) h).card + 1).choose 2) + ∑ t, ell rev p p t

def cross (rev : Bool) (p q : Code) : Nat :=
  (∑ h, (rowSet (root rev p) h).card * (rowSet (root rev q) h).card) +
    ∑ t, (ell rev p q t + ell rev q p t - (if active rev p q t || active rev q p t then 1 else 0))

abbrev Outer := {v : D × D // v.1 < v.2}

def countA (g : D → D → Code) : Nat :=
  ∑ k, ((∑ i, H false (g i k)) + ∑ p : Outer, cross false (g p.1.1 k) (g p.1.2 k))

def countB (g : D → D → Code) : Nat :=
  ∑ i, ((∑ k, H true (g i k)) + ∑ p : Outer, cross true (g i p.1.1) (g i p.1.2))

structure Cell where
  root : D → D → Bool
  diag : Submodule ℂ (D → ℂ)

def member (p : Cell) (v : D → D → ℂ) : Prop :=
  (fun h => v h h) ∈ p.diag ∧ ∀ h j, h ≠ j → p.root h j = false → v h j = 0

theorem member_zero (p : Cell) : member p (fun _ _ => 0) :=
  ⟨p.diag.zero_mem, fun _ _ _ _ => rfl⟩

theorem member_add {p : Cell} {x y : D → D → ℂ} (hx : member p x) (hy : member p y) :
    member p (x + y) :=
  ⟨p.diag.add_mem hx.1 hy.1, fun h j n z => by simp [hx.2 h j n z, hy.2 h j n z]⟩

theorem member_smul {p : Cell} (c : ℂ) {x : D → D → ℂ} (hx : member p x) :
    member p (c • x) :=
  ⟨p.diag.smul_mem c hx.1, fun h j n z => by simp [hx.2 h j n z]⟩

def gridPlane (f : D → D → Cell) : Plane where
  carrier := {x | ∀ i k, member (f i k) (fun h j => x (i,j) (h,k))}
  zero_mem' := fun _ _ => member_zero _
  add_mem' := fun hx hy i k => member_add (hx i k) (hy i k)
  smul_mem' := fun c _ hx i k => member_smul c (hx i k)

def trans (p : Cell) : Cell := ⟨fun h j => p.root j h, p.diag⟩

theorem member_trans (p : Cell) (v : D → D → ℂ) :
    member (trans p) (fun h j => v j h) ↔ member p v :=
  ⟨fun h => ⟨h.1, fun i j n z => h.2 j i n.symm z⟩,
    fun h => ⟨h.1, fun i j n z => h.2 j i n.symm z⟩⟩

def constantMap (ι : Type*) : ℂ →ₗ[ℂ] (ι → ℂ) where
  toFun c _ := c
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def affineMap {ι : Type*} (h : ι → ℂ) : (ℂ × ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun x j := x.1 + x.2 * h j
  map_add' := by intros; ext; dsimp; ring
  map_smul' := by intros; ext; dsimp; ring

def hval (a b : ℂ) (j : D) : ℂ := if j = 0 then a else if j = 1 then b-a else -b

noncomputable def stratumOf (a b : ℂ) : Fin 4 := by
  classical
  exact if b = 2*a then 1 else if a = 2*b then 2 else if a = -b then 3 else 0

noncomputable def codeCell (p : Code) (a b : ℂ) : Cell where
  root := bit p.mask
  diag := if p.dim = 0 then LinearMap.range (constantMap D) else if p.dim = 1 then
    LinearMap.range (affineMap (hval a b)) else ⊤

def orient (rev : Bool) (p : Cell) : Cell := if rev then trans p else p

theorem orient_root (rev : Bool) (p : Code) (a b : ℂ) :
    (orient rev (codeCell p a b)).root = root rev p := by cases rev <;> rfl

theorem orient_diag (rev : Bool) (c : Cell) : (orient rev c).diag = c.diag := by
  cases rev <;> rfl

def Valid (p : Code) (a b : ℂ) : Prop :=
  p.dim = 1 → (a,b) ≠ (0,0) ∧ p.stratum = stratumOf a b

end BR.SC
