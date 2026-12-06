import CoordinateData

/- Finite (111) test for the eight pair spaces of the Conner–Harper–Landsberg
   classification. Coordinates use the cyclic convention of the OMA statement.
   The last vertex is fixed at zero. -/
namespace BorderCoordinateGate
open BorderCoordinateData

abbrev V := Fin 730
abbrev Cse := Fin 8

private def bits (d w i : Nat) := (d >>> (w*i)) % (2^w)
private def vertex (n : Nat) : V := ⟨n % 730, Nat.mod_lt _ (by decide)⟩
private def ground : V := 729
private def coords (s x : Nat) :=
  let a := x/81
  let b := x/9%9
  let c := x%9
  if s == 0 then (a,b) else if s == 1 then (b,c) else (c,a)

-- Each pair is indexed by its outer entries and its inner matrix unit E[l,j].
private def edge (s : Nat) (f : Cse) (u v : V) : Bool :=
  let x := min u.val v.val
  let y := max u.val v.val
  let (a,b) := coords s x
  let j := a%3
  let l := b/3
  let flags := bits planes 11 (9*f.val+3*(a/3)+(2-b%3))
  x < 729 && (if y == 729 then j != l && !(flags.testBit (3*l+j))
    else j == l && j < 2 && flags.testBit (9+j) &&
      y == x + (if s == 0 then 108 else if s == 1 then 12 else 244))

private def Allowed (a b c : Cse) (x y : V) : Prop :=
  edge 0 a x y = true ∨ edge 1 b x y = true ∨ edge 2 c x y = true

def compatible (a b c : Cse) : Submodule ℂ (V → ℂ) where
  carrier := {f | f ground = 0 ∧ ∀ x y, Allowed a b c x y → f x = f y}
  zero_mem' := ⟨rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨by change f ground + g ground = 0; rw [hf.1, hg.1, add_zero],
      fun x y h => congrArg₂ (· + ·) (hf.2 x y h) (hg.2 x y h)⟩
  smul_mem' := by
    intro t f hf
    exact ⟨by change t * f ground = 0; rw [hf.1, mul_zero],
      fun x y h => congrArg (t * ·) (hf.2 x y h)⟩

private def par (x : V) := vertex (bits parents 10 x.val)
private def groupOf (x : V) : Fin 20 := ⟨bits groups 5 x.val % 20, Nat.mod_lt _ (by decide)⟩
private def root (g : Fin 20) := vertex (bits roots 10 g.val)
private def wx (a : Cse) (k : Fin 4) := vertex (bits killX 10 (4*a.val+k.val))
private def wy (a : Cse) (k : Fin 4) := vertex (bits killY 10 (4*a.val+k.val))
private def keep (a : Cse) (i : Fin 15) := vertex (bits kept 10 (15*a.val+i.val))

private def walk : Nat → V → V
  | 0, x => x
  | n+1, x => walk n (par x)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem common_ok : ∀ x : V,
    x = par x ∨ (∀ f : Cse, edge 0 f x (par x) = true) ∨
    (∀ f : Cse, edge 1 f x (par x) = true) ∨
    (∀ f : Cse, edge 2 f x (par x) = true) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem walk_ok : ∀ x : V, walk depth x = root (groupOf x) := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem extra_ok : ∀ (a : Cse) (k : Fin 4),
    edge 0 a (wx a k) (wy a k) = true ∧ root (groupOf (wy a k)) = ground := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cover_ok : ∀ (a : Cse) (g : Fin 20), root g = ground ∨
    (∃ k, root g = root (groupOf (wx a k))) ∨ ∃ i, root g = keep a i := by decide +kernel

private theorem eq_walk {f : V → ℂ} (h : ∀ x, f x = f (par x)) :
    ∀ n x, f x = f (walk n x) := by
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun x => (h x).trans (ih (par x))

private theorem eq_root {a b c : Cse} (f : compatible a b c) (x : V) :
    f.val x = f.val (root (groupOf x)) := by
  rw [← walk_ok]
  apply eq_walk
  intro z
  rcases common_ok z with h | h | h | h
  · exact congrArg f.val h
  · exact f.property.2 _ _ (Or.inl (h a))
  · exact f.property.2 _ _ (Or.inr (Or.inl (h b)))
  · exact f.property.2 _ _ (Or.inr (Or.inr (h c)))

private theorem extra_zero {a b c : Cse} (f : compatible a b c) (k : Fin 4) :
    f.val (root (groupOf (wx a k))) = 0 := by
  calc
    _ = f.val (wx a k) := (eq_root f _).symm
    _ = f.val (wy a k) := f.property.2 _ _ (Or.inl (extra_ok a k).1)
    _ = f.val (root (groupOf (wy a k))) := eq_root f _
    _ = f.val ground := congrArg f.val (extra_ok a k).2
    _ = 0 := f.property.1

theorem intersection_finrank_le (a b c : Cse) :
    Module.finrank ℂ (compatible a b c) ≤ 15 := by
  let proj : compatible a b c →ₗ[ℂ] (Fin 15 → ℂ) :=
    { toFun := fun f i => f.val (keep a i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective proj := by
    intro f g heq
    apply Subtype.ext
    funext x
    rw [eq_root f x, eq_root g x]
    rcases cover_ok a (groupOf x) with h | ⟨k,h⟩ | ⟨i,h⟩
    · rw [h, f.property.1, g.property.1]
    · rw [h, extra_zero f k, extra_zero g k]
    · rw [h]
      exact congrFun heq i
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end BorderCoordinateGate
