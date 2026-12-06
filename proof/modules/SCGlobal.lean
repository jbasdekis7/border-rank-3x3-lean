import SCBlock

namespace BR.SC

def readBlock {f : D → D → Cell} (x : prolongA (gridPlane f)) (k i l : D) :
    block (f i k) (f l k) := by
  refine ⟨fun h j m => x.1 (i,j) (h,k) (l,m), fun m => x.2.1 (l,m) i k, ?_⟩
  intro j
  have e : (fun h m => x.1 (i,j) (h,k) (l,m)) = (fun h m => x.1 (l,m) (h,k) (i,j)) :=
    funext fun h => funext fun m => x.2.2 _ _ _
  rw [e]
  exact x.2.1 (i,j) l k

abbrev Towers (f : D → D → Cell) := (k : D) →
  ((i : D) → same (f i k)) × ((v : Outer) → block (f v.1.1 k) (f v.1.2 k))

def splitGrid {f : D → D → Cell} (x : prolongA (gridPlane f)) : Towers f :=
  fun k => ⟨fun i => ⟨readBlock x k i i, fun h j m => x.2.2 (i,j) (h,k) (i,m)⟩,
    fun v => readBlock x k v.1.1 v.1.2⟩

def assemble {f : D → D → Cell} (w : Towers f) (p q r : I) : ℂ :=
  if hl : p.1 < r.1 then ((w q.2).2 ⟨(p.1,r.1),hl⟩).1 q.1 p.2 r.2
  else if hl : r.1 < p.1 then ((w q.2).2 ⟨(r.1,p.1),hl⟩).1 q.1 r.2 p.2
  else ((w q.2).1 p.1).1.1 q.1 p.2 r.2

theorem assemble_same {f : D → D → Cell} (w : Towers f) (i k h j m : D) :
    assemble w (i,j) (h,k) (i,m) = ((w k).1 i).1.1 h j m := by simp [assemble]

theorem assemble_lt {f : D → D → Cell} (w : Towers f) {i l : D} (hl : i < l) (k h j m : D) :
    assemble w (i,j) (h,k) (l,m) = ((w k).2 ⟨(i,l),hl⟩).1 h j m := by simp [assemble,hl]

theorem assemble_gt {f : D → D → Cell} (w : Towers f) {i l : D} (hl : l < i) (k h j m : D) :
    assemble w (i,j) (h,k) (l,m) = ((w k).2 ⟨(l,i),hl⟩).1 h m j := by simp [assemble,hl,hl.asymm]

theorem assemble_mem {f : D → D → Cell} (w : Towers f) : assemble w ∈ prolongA (gridPlane f) := by
  constructor
  · rintro ⟨l,m⟩ i k
    rcases lt_trichotomy i l with il | rfl | li
    · simpa only [assemble_lt w il] using (((w k).2 ⟨(i,l),il⟩).2.1 m)
    · simpa only [assemble_same] using (((w k).1 i).1.2.1 m)
    · simpa only [assemble_gt w li] using (((w k).2 ⟨(l,i),li⟩).2.2 m)
  · rintro ⟨i,j⟩ ⟨h,k⟩ ⟨l,m⟩
    rcases lt_trichotomy i l with il | rfl | li
    · rw [assemble_lt w il,assemble_gt w il]
    · rw [assemble_same,assemble_same]
      exact ((w k).1 i).2 h j m
    · rw [assemble_gt w li,assemble_lt w li]

def gridEquiv (f : D → D → Cell) : prolongA (gridPlane f) ≃ₗ[ℂ] Towers f where
  toFun := splitGrid
  invFun w := ⟨assemble w, assemble_mem w⟩
  left_inv x := by
    apply Subtype.ext
    funext ⟨i,j⟩ ⟨h,k⟩ ⟨l,m⟩
    change assemble _ _ _ _ = _
    rcases lt_trichotomy i l with il | rfl | li
    · rw [assemble_lt _ il]
      rfl
    · rw [assemble_same]
      rfl
    · rw [assemble_gt _ li]
      exact x.2.2 (l,m) (h,k) (i,j)
  right_inv w := by
    funext k
    apply Prod.ext
    · funext i
      apply Subtype.ext
      apply Subtype.ext
      exact funext fun h => funext fun j => funext fun m => assemble_same w i k h j m
    · funext v
      apply Subtype.ext
      exact funext fun h => funext fun j => funext fun m => assemble_lt w v.2 k h j m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flipped (f : D → D → Cell) (i k : D) := trans (f k i)

theorem flipped_plane (f : D → D → Cell) (x : P) :
    (fun p q : I => x q.swap p.swap) ∈ gridPlane (flipped f) ↔ x ∈ gridPlane f := by
  constructor
  · intro h i k
    exact (member_trans (f i k) (fun r c => x (i,c) (r,k))).mp (h k i)
  · intro h i k
    exact (member_trans (f k i) (fun r c => x (k,c) (r,i))).mpr (h k i)

def flipT (x : T) : T := fun p q r => x q.swap p.swap r.swap

theorem flipped_prolong (f : D → D → Cell) (x : T) :
    flipT x ∈ prolongA (gridPlane (flipped f)) ↔ x ∈ prolongB (gridPlane f) := by
  constructor
  · rintro ⟨h,s⟩
    exact ⟨fun r => (flipped_plane f _).mp (h r.swap), fun p q r => s q.swap p.swap r.swap⟩
  · rintro ⟨h,s⟩
    exact ⟨fun r => (flipped_plane f _).mpr (h r.swap), fun p q r => s q.swap p.swap r.swap⟩

def transposeEquiv (f : D → D → Cell) :
    prolongB (gridPlane f) ≃ₗ[ℂ] prolongA (gridPlane (flipped f)) where
  toFun u := ⟨flipT u.1, (flipped_prolong f _).mpr u.2⟩
  invFun u := ⟨flipT u.1, (flipped_prolong f _).mp u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BR.SC
