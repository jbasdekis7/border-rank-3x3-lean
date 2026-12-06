import SCCut

namespace BR.SC

abbrev Array3 := D → D → D → ℂ

def block (p q : Cell) : Submodule ℂ Array3 where
  carrier := {v | (∀ m, member p (fun h j => v h j m)) ∧ ∀ j, member q (fun h m => v h j m)}
  zero_mem' := ⟨fun _ => member_zero _, fun _ => member_zero _⟩
  add_mem' := fun x y => ⟨fun m => member_add (x.1 m) (y.1 m), fun j => member_add (x.2 j) (y.2 j)⟩
  smul_mem' := fun c _ x => ⟨fun m => member_smul c (x.1 m), fun j => member_smul c (x.2 j)⟩

def same (p : Cell) : Submodule ℂ (block p p) where
  carrier := {v | ∀ h j m, v.1 h j m = v.1 h m j}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun x y h j m => congrArg₂ (·+·) (x h j m) (y h j m)
  smul_mem' := fun c _ x h j m => congrArg (c * ·) (x h j m)

theorem off_member {r : D → D → Bool} {h j : D} (hm : j ∈ rowSet r h) :
    h ≠ j ∧ r h j = true := (Finset.mem_filter.mp hm).2

theorem absent_member {r : D → D → Bool} {h j : D} (hm : h ∈ absent r j) :
    h ≠ j ∧ r h j = false := (Finset.mem_filter.mp hm).2

def leftCut {p q : Cell} (x : block p q) (m : D) : L p q m :=
  cutMk (fun h => x.1 h h m) (x.2.1 m).1 (fun h hm =>
    (x.2.2 h).2 h m (absent_member hm).1 (absent_member hm).2)

def rightCut {p q : Cell} (x : block p q) (j : D) : L q p j :=
  cutMk (fun h => x.1 h j h) (x.2.2 j).1 (fun h hj =>
    (x.2.1 h).2 h j (absent_member hj).1 (absent_member hj).2)

abbrev Free (p q : Cell) := (h : D) → rowSet p.root h → rowSet q.root h → ℂ
abbrev BlockData (p q : Cell) := Free p q × ((t : D) → matched p q t)

def pack {p q : Cell} (x : block p q) : BlockData p q :=
  ⟨fun h j m => x.1 h j m, fun t => matchMk (leftCut x t) (rightCut x t) rfl⟩

def off {p q : Cell} (f : Free p q) (h j m : D) : ℂ :=
  if hj : j ∈ rowSet p.root h then if hm : m ∈ rowSet q.root h then f h ⟨j,hj⟩ ⟨m,hm⟩ else 0 else 0

def fill {p q : Cell} (w : BlockData p q) (h j m : D) : ℂ :=
  if h = j then (w.2 m).1.1.1.1 h else if h = m then (w.2 j).1.2.1.1 h else off w.1 h j m

theorem fill_left {p q : Cell} (w : BlockData p q) (h t : D) :
    fill w h h t = (w.2 t).1.1.1.1 h := by simp [fill]

theorem fill_right {p q : Cell} (w : BlockData p q) (h t : D) :
    fill w h t h = (w.2 t).1.2.1.1 h := by
  by_cases h' : h = t
  · subst t
    rw [fill_left,matched_eq]
  · simp [fill,h']

theorem fill_free {p q : Cell} (w : BlockData p q) (h : D)
    (j : rowSet p.root h) (m : rowSet q.root h) : fill w h j m = w.1 h j m := by
  simp [fill,off,(off_member j.2).1,(off_member m.2).1,j.2,m.2]

theorem fill_mem {p q : Cell} (w : BlockData p q) : fill w ∈ block p q := by
  constructor
  · intro m
    constructor
    · simpa only [fill_left] using (w.2 m).1.1.1.2
    · intro h j hj hz
      by_cases hm : h = m
      · subst m
        change fill w h j h = 0
        rw [fill_right w]
        exact cut_zero (w.2 j).1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hz⟩)
      · have hn : j ∉ rowSet p.root h := fun jm => by simpa [hz] using (off_member jm).2
        simp [fill,hj,hm,off,hn]
  · intro j
    constructor
    · simpa only [fill_right] using (w.2 j).1.2.1.2
    · intro h m hm hz
      by_cases hj : h = j
      · subst j
        change fill w h h m = 0
        rw [fill_left w]
        exact cut_zero (w.2 m).1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,hz⟩)
      · have hn : m ∉ rowSet q.root h := fun mm => by simpa [hz] using (off_member mm).2
        by_cases jm : j ∈ rowSet p.root h <;> simp [fill,hj,hm,off,hn,jm]

theorem fill_pack {p q : Cell} (x : block p q) : fill (pack x) = x.1 := by
  funext h j m
  by_cases hj : h = j
  · subst j
    rw [fill_left]
    rfl
  by_cases hm : h = m
  · subst m
    rw [fill_right]
    rfl
  by_cases jp : j ∈ rowSet p.root h
  · by_cases mq : m ∈ rowSet q.root h
    · exact fill_free (pack x) h ⟨j,jp⟩ ⟨m,mq⟩
    · have hz : q.root h m = false := by simpa [rowSet,hm] using mq
      simp [fill,hj,hm,off,jp,mq,(x.2.2 j).2 h m hm hz]
  · have hz : p.root h j = false := by simpa [rowSet,hj] using jp
    simp [fill,hj,hm,off,jp,(x.2.1 m).2 h j hj hz]

def blockEquiv (p q : Cell) : block p q ≃ₗ[ℂ] BlockData p q where
  toFun := pack
  invFun w := ⟨fill w,fill_mem w⟩
  left_inv x := Subtype.ext (fill_pack x)
  right_inv w := by
    apply Prod.ext
    · funext h j m
      exact fill_free w h j m
    · funext t
      apply Subtype.ext
      apply Prod.ext
      · exact Subtype.ext (Subtype.ext (funext fun h => fill_left w h t))
      · exact Subtype.ext (Subtype.ext (funext fun h => fill_right w h t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Sorted (s : Finset D) := {p : s × s // p.1 ≤ p.2}
abbrev SameData (p : Cell) := ((h : D) → Sorted (rowSet p.root h) → ℂ) × ((t : D) → L p p t)

def ordered {s : Finset D} (j m : s) : Sorted s :=
  ⟨(min j m,max j m), (min_le_left _ _).trans (le_max_left _ _)⟩

theorem ordered_comm {s : Finset D} (j m : s) : ordered j m = ordered m j := by
  apply Subtype.ext
  exact Prod.ext (min_comm _ _) (max_comm _ _)

theorem ordered_self {s : Finset D} (jm : Sorted s) : ordered jm.1.1 jm.1.2 = jm := by
  apply Subtype.ext
  exact Prod.ext (min_eq_left jm.2) (max_eq_right jm.2)

def expand {p : Cell} (x : SameData p) : BlockData p p :=
  ⟨fun h j m => x.1 h (ordered j m), fun t => matchMk (x.2 t) (x.2 t) rfl⟩

def reduceData {p : Cell} (w : BlockData p p) : SameData p :=
  ⟨fun h jm => w.1 h jm.1.1 jm.1.2, fun t => (w.2 t).1.1⟩

theorem reduce_expand {p : Cell} (w : SameData p) : reduceData (expand w) = w := by
  apply Prod.ext
  · funext h jm
    exact congrArg (w.1 h) (ordered_self jm)
  · rfl

theorem expand_symmetric {p : Cell} (w : SameData p) (h j m : D) :
    fill (expand w) h j m = fill (expand w) h m j := by
  by_cases hj : h = j
  · subst j
    rw [fill_left,fill_right]
    rfl
  by_cases hm : h = m
  · subst m
    rw [fill_left,fill_right]
    rfl
  by_cases jp : j ∈ rowSet p.root h <;> by_cases mp : m ∈ rowSet p.root h <;>
    simp [fill,hj,hm,off,jp,mp,expand,ordered_comm]

theorem expand_packed {p : Cell} (u : same p) :
    expand (reduceData (pack u.1)) = pack u.1 := by
  apply Prod.ext
  · funext h j m
    by_cases jm : j ≤ m
    · simp [expand,reduceData,ordered,min_eq_left jm,max_eq_right jm,pack]
    · have mj := le_of_not_ge jm
      simpa [expand,reduceData,ordered,min_eq_right mj,max_eq_left mj,pack] using u.2 h m j
  · funext t
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext (Subtype.ext (funext fun h => u.2 h h t))

def sameEquiv (p : Cell) : same p ≃ₗ[ℂ] SameData p where
  toFun x := reduceData (blockEquiv p p x.1)
  invFun w := ⟨(blockEquiv p p).symm (expand w), expand_symmetric w⟩
  left_inv x := by
    apply Subtype.ext
    apply (blockEquiv p p).injective
    change blockEquiv p p ((blockEquiv p p).symm _) = _
    rw [LinearEquiv.apply_symm_apply]
    exact expand_packed x
  right_inv w := by
    change reduceData ((blockEquiv p p) ((blockEquiv p p).symm _)) = _
    rw [LinearEquiv.apply_symm_apply,reduce_expand]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BR.SC
