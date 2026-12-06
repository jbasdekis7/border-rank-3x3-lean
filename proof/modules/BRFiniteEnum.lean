import BRFinite

namespace BR.FG

def packRow (r : Fin 3 → Cell) : Row := (r 0, r 1, r 2)

def pack (g : Grid) : Board := (packRow (g 0), packRow (g 1), packRow (g 2))

theorem unpack (g : Grid) : asGrid (pack g) = g := by
  funext i s
  fin_cases i <;> fin_cases s <;> rfl

def weight (r : Row) : Nat := size r.1 + size r.2.1 + size r.2.2

def north (v u : Row) : Bool := fits v.1 u.1 && fits v.2.1 u.2.1 && fits v.2.2 u.2.2

def rows : List Row := (List.finRange 17).flatMap fun x =>
  ((List.finRange 17).filter (fun y => fits y x && size x + size y ≤ 7)).flatMap fun y =>
    ((List.finRange 17).filter (fun z => fits z y && size x + size y + size z ≤ 7)).map
      fun z => (x,y,z)

def cellWeight : Nat → List Cell
  | 0 => [0]
  | 1 => [1]
  | 2 => [2,4]
  | 3 => [3,5,6]
  | 4 => [7,14,15,16]
  | 5 => [8,9,11]
  | 6 => [10,12]
  | 7 => [13]
  | _ => []

def within (n : Nat) : List Cell :=
  if n = 0 then [0] else if n = 1 then [0,1] else (List.finRange 17).filter fun c => size c ≤ n

def rowsOf (n : Nat) : List Row := (within n).flatMap fun x =>
  ((within (n-size x)).filter (fits · x)).flatMap fun y =>
    ((cellWeight (n-size x-size y)).filter (fits · y)).map fun z => (x,y,z)

def boards : List Board := rows.flatMap fun u =>
  (List.range (8-weight u)).flatMap fun m =>
    ((rowsOf m).filter (north · u)).flatMap fun v =>
      ((rowsOf (7-weight u-m)).filter (north · v)).map fun w => (u,v,w)

private theorem row_mem {x y z : Cell} (hxy : fits y x = true) (hyz : fits z y = true)
    (hw : size x + size y + size z ≤ 7) : (x,y,z) ∈ rows := by
  exact List.mem_flatMap.mpr ⟨x, List.mem_finRange x, List.mem_flatMap.mpr ⟨y,
    List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hxy]; omega⟩,
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨List.mem_finRange z, by simp [hyz, hw]⟩, rfl⟩⟩⟩

private theorem mem_within (c : Cell) (n : Nat) (h : size c ≤ n) : c ∈ within n := by
  have h₀ : ∀ x : Cell, size x ≤ 0 → x ∈ ([0] : List Cell) := by decide +kernel
  have h₁ : ∀ x : Cell, size x ≤ 1 → x ∈ ([0,1] : List Cell) := by decide +kernel
  unfold within
  split_ifs with ha hb
  · exact h₀ c (ha ▸ h)
  · exact h₁ c (hb ▸ h)
  · exact List.mem_filter.mpr ⟨List.mem_finRange c, by simpa using h⟩

private theorem exact_row {x y z : Cell} (hxy : fits y x = true) (hyz : fits z y = true) :
    (x,y,z) ∈ rowsOf (size x + size y + size z) := by
  have hz : ∀ c : Cell, c ∈ cellWeight (size c) := by decide +kernel
  have hr : size x + size y + size z - size x - size y = size z := by omega
  have hm : z ∈ cellWeight (size x + size y + size z - size x - size y) := hr.symm ▸ hz z
  exact List.mem_flatMap.mpr ⟨x, mem_within _ _ (by omega), List.mem_flatMap.mpr ⟨y,
    List.mem_filter.mpr ⟨mem_within _ _ (by omega), hxy⟩,
    List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hm, hyz⟩, rfl⟩⟩⟩

theorem covered (g : Grid) (hg : Admissible g) : pack g ∈ boards := by
  let u := packRow (g 0)
  let v := packRow (g 1)
  let w := packRow (g 2)
  have sum7 : weight u + weight v + weight w = 7 := by
    simpa [u,v,w,weight,packRow,Fin.sum_univ_three] using hg.1
  have hr (i : Fin 3) : packRow (g i) ∈ rowsOf (weight (packRow (g i))) :=
    exact_row (hg.2.2 i 0) (hg.2.2 i 1)
  have hn (i : Fin 2) : north (packRow (g i.succ)) (packRow (g i.castSucc)) = true := by
    simp [north, packRow, hg.2.1 i]
  have hu : u ∈ rows := row_mem (hg.2.2 0 0) (hg.2.2 0 1) (by change weight u ≤ 7; omega)
  have hw : 7 - weight u - weight v = weight w := by omega
  exact List.mem_flatMap.mpr ⟨u, hu, List.mem_flatMap.mpr
    ⟨weight v, List.mem_range.mpr (by omega), List.mem_flatMap.mpr
      ⟨v, List.mem_filter.mpr ⟨hr 1, hn 0⟩,
    List.mem_map.mpr ⟨w, List.mem_filter.mpr
      ⟨hw.symm ▸ hr 2, hn 1⟩, rfl⟩⟩⟩⟩

def eraseCell (c : Cell) : Cell := ⟨(base c).val, by have h := (base c).isLt; omega⟩

def eraseRow (r : Row) : Row := (eraseCell r.1,eraseCell r.2.1,eraseCell r.2.2)

def erase (b : Board) : Board := (eraseRow b.1,eraseRow b.2.1,eraseRow b.2.2)

def profiles : List Board := (boards.map erase).eraseDups

theorem profile_covered (g : Grid) (hg : Admissible g) : erase (pack g) ∈ profiles := by
  simpa [profiles] using List.mem_map.mpr ⟨pack g, covered g hg, rfl⟩

def candidates : List Board := (List.finRange 8).map candidateBoard

def passes (b : Board) : Bool := 16 ≤ total false (asGrid b) && 16 ≤ total true (asGrid b)

end BR.FG
