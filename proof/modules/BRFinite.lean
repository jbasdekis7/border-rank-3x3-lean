import CoordinateData

namespace BR.FG

abbrev Cell := Fin 17
abbrev Grid := Fin 3 → Fin 3 → Cell

def base (c : Cell) : Fin 14 := if h : c.val < 14 then ⟨c.val, h⟩ else 7

def refine (c : Fin 14) (s : Fin 4) : Cell :=
  if c.val = 7 then
    match s.val with
    | 1 => 14
    | 2 => 15
    | 3 => 16
    | _ => 7
  else ⟨c.val, by omega⟩

def mask (c : Cell) : Nat :=
  match c.val with
  | 0 => 0
  | 1 => 2
  | 2 | 3 => 3
  | 4 | 5 => 10
  | 9 | 10 => 15
  | 11 | 12 => 43
  | 13 => 47
  | _ => 11

def diagDim (c : Cell) : Nat :=
  match c.val with
  | 0 | 1 | 2 | 4 | 6 => 0
  | 8 | 10 | 12 | 13 => 2
  | _ => 1

def size (c : Cell) : Nat :=
  match c.val with
  | 0 => 0
  | 1 => 1
  | 2 | 4 => 2
  | 3 | 5 | 6 => 3
  | 8 | 9 | 11 => 5
  | 10 | 12 => 6
  | 13 => 7
  | _ => 4

def stratum (c : Cell) : Fin 4 :=
  match c.val with
  | 5 | 14 => 1
  | 3 | 15 => 2
  | 16 => 3
  | _ => 0

def fits (c p : Cell) : Bool :=
  (mask c &&& mask p) == mask c && diagDim c ≤ diagDim p &&
    (diagDim c != 1 || diagDim p != 1 || stratum c == stratum p)

def Admissible (g : Grid) : Prop :=
  (∑ i, ∑ s, size (g i s)) = 7 ∧
  (∀ (i : Fin 2) (s : Fin 3), fits (g i.succ s) (g i.castSucc s) = true) ∧
  ∀ (i : Fin 3) (s : Fin 2), fits (g i s.succ) (g i s.castSucc) = true

def root (c : Cell) (h j : Fin 3) : Bool :=
  h != j && (mask c).testBit (2*h.val + (if j < h then j.val else j.val-1))

def has (tr : Bool) (c : Cell) (h j : Fin 3) : Bool :=
  if tr then root c j h else root c h j

def diagClass (s : Fin 4) (i : Fin 3) : Fin 3 :=
  if s = 1 ∧ i = 1 then 0
  else if s = 2 ∧ i = 2 then 1
  else if s = 3 ∧ i = 2 then 0
  else i

def projRank (p : Cell) (J : Finset (Fin 3)) : Nat :=
  if J = ∅ then 0 else
  if diagDim p = 0 then 1 else
  if diagDim p = 2 then J.card else min 2 (J.image (diagClass (stratum p))).card

def absent (tr : Bool) (q : Cell) (t : Fin 3) : Finset (Fin 3) :=
  Finset.univ.filter fun h => h ≠ t ∧ has tr q h t = false

def ell (tr : Bool) (p q : Cell) (t : Fin 3) : Nat :=
  1 + diagDim p - projRank p (absent tr q t)

def eta (tr : Bool) (p q : Cell) (t : Fin 3) : Nat :=
  let J := absent tr q t
  if projRank p J < projRank p (insert t J) then 1 else 0

def rowCount (tr : Bool) (p : Cell) (h : Fin 3) : Nat :=
  (Finset.univ.filter fun j => has tr p h j = true).card

def H (tr : Bool) (p : Cell) : Nat :=
  (∑ h, let n := rowCount tr p h; n*(n+1)/2) + ∑ t, ell tr p p t

def D (tr : Bool) (p q : Cell) : Nat :=
  (∑ h, rowCount tr p h * rowCount tr q h) +
  ∑ t, (ell tr p q t + ell tr q p t - max (eta tr p q t) (eta tr q p t))

def lineTotal (tr : Bool) (p q r : Cell) : Nat :=
  H tr p + H tr q + H tr r + D tr p q + D tr p r + D tr q r

def total (tr : Bool) (g : Grid) : Nat :=
  ∑ u, if tr then lineTotal tr (g u 0) (g u 1) (g u 2)
             else lineTotal tr (g 0 u) (g 1 u) (g 2 u)

def flags (c : Cell) : Nat :=
  let m := mask c
  ((m &&& 3) <<< 1) + ((m &&& 4) <<< 1) + ((m &&& 56) <<< 2) +
    (if diagDim c = 0 ∨ diagDim c = 1 ∧ stratum c = 1 then 512 else 0) +
    (if diagDim c = 0 ∨ diagDim c = 1 ∧ stratum c = 2 then 1024 else 0)

abbrev Three (α : Type) := α × α × α
abbrev Row := Three Cell
abbrev Board := Three Row

def entry {α : Type} (r : Three α) (i : Fin 3) : α :=
  match i.val with
  | 0 => r.1
  | 1 => r.2.1
  | _ => r.2.2

def asGrid (b : Board) : Grid := fun i s => entry (entry b i) s

def cornerBoard (x y z : Cell) : Board := ((x,y,0),(z,0,0),(0,0,0))

def candidateBoard (f : Fin 8) : Board :=
  match f.val with
  | 0 => cornerBoard 3 3 1
  | 1 => cornerBoard 5 1 5
  | 2 => cornerBoard 8 1 1
  | 3 => cornerBoard 10 0 1
  | 4 => cornerBoard 10 1 0
  | 5 => cornerBoard 12 0 1
  | 6 => cornerBoard 12 1 0
  | _ => cornerBoard 13 0 0

def candidate (f : Fin 8) : Grid := asGrid (candidateBoard f)

theorem candidate_flags : ∀ (f : Fin 8) (i s : Fin 3),
    flags (candidate f i s) =
      (BorderCoordinateData.planes >>> (11 * (9*f.val + 3*i.val + s.val))) % (2^11) := by
  decide +kernel

end BR.FG
