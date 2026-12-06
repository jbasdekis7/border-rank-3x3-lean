import BRFlags
import CoordinateGate

namespace BR
namespace Join

private abbrev V := BorderCoordinateGate.V
private def ix (p : I) := 3 * p.1.val + p.2.val
private theorem ix_lt (p : I) : ix p < 9 := by
  have := p.1.isLt
  have := p.2.isLt
  unfold ix
  omega

private def un (n : Nat) : I := (Fin.ofNat 3 (n / 3), Fin.ofNat 3 n)
private theorem un_ix (p : I) : un (ix p) = p := by
  obtain ⟨i,j⟩ := p
  apply Prod.ext <;> apply Fin.ext <;> simp [un, ix, Fin.ofNat]
  omega

private def pack (p q r : I) : V :=
  ⟨81 * ix p + 9 * ix q + ix r, by
    have := ix_lt p
    have := ix_lt q
    have := ix_lt r
    omega⟩

private theorem pack_lt (p q r : I) : (pack p q r).val < 729 := by
  have := ix_lt p
  have := ix_lt q
  have := ix_lt r
  change 81 * ix p + 9 * ix q + ix r < 729
  omega

private def pos (s : Fin 3) (p q r : I) : V :=
  if s.val = 0 then pack p q r else if s.val = 1 then pack r p q else pack q r p

private def coords (s x : Nat) :=
  let a := x / 81
  let b := x / 9 % 9
  let c := x % 9
  if s == 0 then (a,b) else if s == 1 then (b,c) else (c,a)

private theorem digits_pack (p q r : I) :
    (pack p q r).val / 81 = ix p ∧ (pack p q r).val / 9 % 9 = ix q ∧
    (pack p q r).val % 9 = ix r := by
  have := ix_lt p
  have := ix_lt q
  have := ix_lt r
  simp only [pack]
  omega

private theorem coords_pos (s : Fin 3) (p q r : I) :
    coords s.val (pos s p q r).val = (ix p, ix q) := by
  fin_cases s <;> simp [pos, coords, (digits_pack _ _ _).1, (digits_pack _ _ _).2.1,
    (digits_pack _ _ _).2.2]

private theorem pos_lt (s : Fin 3) (p q r : I) : (pos s p q r).val < 729 := by
  fin_cases s <;> apply pack_lt

private def eval (t : T) (x : V) : ℂ := if x.val < 729 then
  t (un (x.val / 81)) (un (x.val / 9 % 9)) (un (x.val % 9)) else 0

private theorem eval_pack (t : T) (p q r : I) : eval t (pack p q r) = t p q r := by
  simp [eval, pack_lt, (digits_pack _ _ _).1, (digits_pack _ _ _).2.1,
    (digits_pack _ _ _).2.2, un_ix]

private def atPair (s : Fin 3) (t : T) (r : I) : P :=
  if s.val = 0 then fun p q => t p q r else if s.val = 1 then fun p q => t r p q
  else fun p q => t q r p

private theorem eval_pos (s : Fin 3) (t : T) (p q r : I) :
    eval t (pos s p q r) = atPair s t r p q := by
  fin_cases s <;> apply eval_pack

private theorem exists_pos (s : Fin 3) (x : V) (hx : x.val < 729) :
    ∃ p q r, x = pos s p q r := by
  let a := un (x.val / 81)
  let b := un (x.val / 9 % 9)
  let c := un (x.val % 9)
  have h : x = pack a b c := by
    apply Fin.ext
    change x.val = 81 * ix a + 9 * ix b + ix c
    simp only [a, b, c, un, ix, Fin.ofNat]
    omega
  fin_cases s
  · exact ⟨a,b,c,h⟩
  · exact ⟨b,c,a,h⟩
  · exact ⟨c,a,b,h⟩

private def off (s : Fin 3) := if s.val == 0 then 108 else if s.val == 1 then 12 else 244

private theorem next_pos (s : Fin 3) (i k : D) (j : Fin 2) (r : I) :
    (pos s (i,j.succ) (j.succ,k) r).val =
    (pos s (i,j.castSucc) (j.castSucc,k) r).val + off s := by
  fin_cases s <;> simp [pos, pack, ix, off] <;> omega

private def edge (s : Nat) (f : Fin 8) (u v : V) : Bool :=
  let x := min u.val v.val
  let y := max u.val v.val
  let (a,b) := coords s x
  let j := a%3
  let l := b/3
  let m := (BorderCoordinateData.planes >>> (11*(9*f.val+3*(a/3)+(2-b%3)))) % 2048
  x < 729 && (if y == 729 then j != l && !(m.testBit (3*l+j))
    else j == l && j < 2 && m.testBit (9+j) &&
      y == x + (if s == 0 then 108 else if s == 1 then 12 else 244))

private theorem edge_comm (s : Nat) (f : Fin 8) (u v : V) : edge s f u v = edge s f v u := by
  simp only [edge, min_comm u.val v.val, max_comm u.val v.val]

private theorem ix_fst (p : I) : ix p / 3 = p.1.val := by
  have := p.2.isLt
  unfold ix
  omega

private theorem ix_snd (p : I) : ix p % 3 = p.2.val := by
  have := p.2.isLt
  unfold ix
  omega

private theorem ordered {s : Fin 3} {f : Fin 8} {t : T}
    (ht : ∀ r : I, (∀ i k j h : D, j ≠ h → (flags f i k).testBit (3*h.val+j.val) = false →
        atPair s t r (i,j) (h,k) = 0) ∧
      (∀ (i k : D) (j : Fin 2), (flags f i k).testBit (9+j.val) = true →
        atPair s t r (i,j.castSucc) (j.castSucc,k) = atPair s t r (i,j.succ) (j.succ,k)))
    (x y : V) (hxy : x.val ≤ y.val) (he : edge s.val f x y = true) : eval t x = eval t y := by
  have hx : x.val < 729 := by
    by_contra hn
    simp [edge, min_eq_left hxy, hn] at he
  obtain ⟨p,q,r,rfl⟩ := exists_pos s x hx
  simp only [edge, min_eq_left hxy, max_eq_right hxy, coords_pos, ix_fst, ix_snd] at he
  change (decide ((pos s p q r).val < 729) && (if y.val == 729 then
    p.2.val != q.1.val && !((flags f p.1 q.2).testBit (3*q.1.val+p.2.val))
    else p.2.val == q.1.val && decide (p.2.val < 2) && (flags f p.1 q.2).testBit (9+p.2.val) &&
      y.val == (pos s p q r).val + off s)) = true at he
  rw [eval_pos]
  by_cases hy : y.val = 729
  · simp [hy, pos_lt] at he
    rw [eval, if_neg (by omega)]
    exact (ht r).1 p.1 q.2 p.2 q.1 (fun h => he.1 (congrArg Fin.val h)) he.2
  · simp [hy, pos_lt] at he
    obtain ⟨⟨⟨hh, hj⟩, hm⟩, heq⟩ := he
    let j : Fin 2 := ⟨p.2.val,by omega⟩
    have hp : p.2 = j.castSucc := Fin.ext rfl
    have hq : q.1 = j.castSucc := Fin.ext hh.symm
    have pp : p = (p.1, j.castSucc) := Prod.ext rfl hp
    have qq : q = (j.castSucc, q.2) := Prod.ext hq rfl
    have hv : y = pos s (p.1,j.succ) (j.succ,q.2) r := by
      apply Fin.ext
      exact heq.trans ((congrArg (· + off s)
        (congrArg₂ (fun u v => (pos s u v r).val) pp qq)).trans (next_pos s p.1 q.2 j r).symm)
    rw [hv, eval_pos]
    exact (congrArg₂ (atPair s t r) pp qq).trans ((ht r).2 p.1 q.2 j hm)

private theorem edge_sound {s : Fin 3} {f : Fin 8} {t : T} {E : Plane}
    (h : Realizes E f) (ht : ∀ r, atPair s t r ∈ E) (x y : V) (he : edge s.val f x y = true) :
    eval t x = eval t y := by
  rcases le_total x.val y.val with hxy | hyx
  · exact ordered (fun r => h _ (ht r)) x y hxy he
  · exact (ordered (fun r => h _ (ht r)) y x hyx ((edge_comm _ _ _ _).symm.trans he)).symm

private def toCompatible {e : Triple} {a b c : Fin 8}
    (ha : Realizes e.ab a) (hb : Realizes e.bc b) (hc : Realizes e.ca c) :
    joint e.ab e.bc e.ca →ₗ[ℂ] BorderCoordinateGate.compatible a b c where
  toFun v := ⟨eval v.val, by
    change eval v.val (729 : V) = 0 ∧ ∀ x y,
      (edge 0 a x y = true ∨ edge 1 b x y = true ∨ edge 2 c x y = true) →
        eval v.val x = eval v.val y
    refine ⟨rfl, ?_⟩
    intro x y he
    rcases he with he | he | he
    · exact edge_sound (s := 0) ha v.property.1 x y he
    · exact edge_sound (s := 1) hb v.property.2.1 x y he
    · exact edge_sound (s := 2) hc v.property.2.2 x y he⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    by_cases hx : x.val < 729 <;> simp [eval, hx]
  map_smul' z v := by
    apply Subtype.ext
    funext x
    by_cases hx : x.val < 729 <;> simp [eval, hx]

theorem joint_finrank_le {e : Triple} {a b c : Fin 8}
    (ha : Realizes e.ab a) (hb : Realizes e.bc b) (hc : Realizes e.ca c) :
    Module.finrank ℂ (joint e.ab e.bc e.ca) ≤ 15 := by
  have hi : Function.Injective (toCompatible ha hb hc) := by
    intro v w h
    apply Subtype.ext
    funext p q r
    have hv := congrArg (fun u : BorderCoordinateGate.compatible a b c => u.val (pack p q r)) h
    change eval v.val (pack p q r) = eval w.val (pack p q r) at hv
    simpa only [eval_pack] using hv
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans
    (BorderCoordinateGate.intersection_finrank_le a b c)

end Join

theorem not_feasible_of_realizes {e : Triple} (ha : ∃ a, Realizes e.ab a)
    (hb : ∃ b, Realizes e.bc b) (hc : ∃ c, Realizes e.ca c) : ¬ Feasible e := by
  rintro ⟨_, _, _, h⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  have := Join.joint_finrank_le ha hb hc
  omega
end BR
