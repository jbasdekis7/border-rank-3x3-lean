import SCCode

namespace BR.SC

open scoped Classical

def restriction (S : Submodule ℂ (D → ℂ)) (J : Finset D) : S →ₗ[ℂ] (J → ℂ) where
  toFun v j := v.1 j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

abbrev cut (S : Submodule ℂ (D → ℂ)) (J : Finset D) := LinearMap.ker (restriction S J)

def cutMk {S : Submodule ℂ (D → ℂ)} {J : Finset D} (v : D → ℂ)
    (hv : v ∈ S) (z : ∀ j ∈ J, v j = 0) : cut S J :=
  ⟨⟨v,hv⟩, funext fun j => z j j.2⟩

theorem cut_zero {S : Submodule ℂ (D → ℂ)} {J : Finset D} (v : cut S J)
    {h : D} (hh : h ∈ J) : v.1.1 h = 0 :=
  congrFun (show restriction S J v.1 = 0 from v.2) ⟨h,hh⟩

def evalCut (S : Submodule ℂ (D → ℂ)) (J : Finset D) (t : D) : cut S J →ₗ[ℂ] ℂ where
  toFun v := v.1.1 t
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def insertKer (S : Submodule ℂ (D → ℂ)) (J : Finset D) (t : D) :
    (LinearMap.ker (evalCut S J t)) ≃ₗ[ℂ] cut S (insert t J) where
  toFun u := cutMk u.1.1.1 u.1.1.2 (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact u.2
    · exact cut_zero u.1 hj)
  invFun v := ⟨cutMk v.1.1 v.1.2 (fun j hj => cut_zero v (Finset.mem_insert_of_mem hj)),
    cut_zero v (Finset.mem_insert_self t J)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev L (p q : Cell) (t : D) := cut p.diag (absent q.root t)

def diff (p q : Cell) (t : D) : (L p q t × L q p t) →ₗ[ℂ] ℂ where
  toFun w := w.1.1.1 t - w.2.1.1 t
  map_add' := by intros; dsimp; ring
  map_smul' := by intros; dsimp; ring

abbrev matched (p q : Cell) (t : D) := LinearMap.ker (diff p q t)

theorem matched_eq {p q : Cell} {t : D} (w : matched p q t) :
    w.1.1.1.1 t = w.1.2.1.1 t := sub_eq_zero.mp w.2

def matchMk {p q : Cell} {t : D} (u : L p q t) (v : L q p t) (eq : u.1.1 t = v.1.1 t) :
    matched p q t := ⟨(u,v), sub_eq_zero.mpr eq⟩

theorem scalar_range_dim {M : Type*} [AddCommGroup M] [Module ℂ M] (g : M →ₗ[ℂ] ℂ) :
    Module.finrank ℂ (LinearMap.range g) = if g = 0 then 0 else 1 := by
  classical
  by_cases hz : g = 0
  · subst g
    simp
  · have hpos : Module.finrank ℂ (LinearMap.range g) ≠ 0 := fun h =>
      hz (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
    have hle := Submodule.finrank_le (LinearMap.range g)
    rw [Module.finrank_self] at hle
    simp only [if_neg hz]
    omega

theorem gain_iff {S : Submodule ℂ (D → ℂ)} (J : Finset D) (t : D) :
    Module.finrank ℂ (LinearMap.range (restriction S J)) <
      Module.finrank ℂ (LinearMap.range (restriction S (insert t J))) ↔ evalCut S J t ≠ 0 := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := cut S J) (V₂ := ℂ) (evalCut S J t)
  rw [(insertKer S J t).finrank_eq, scalar_range_dim (M := cut S J) (evalCut S J t)] at h
  have hJ := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := S) (V₂ := J → ℂ) (restriction S J)
  have ht := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := S) (V₂ := ↥(insert t J) → ℂ)
    (restriction S (insert t J))
  change _ + Module.finrank ℂ (cut S J) = _ at hJ
  change _ + Module.finrank ℂ (cut S (insert t J)) = _ at ht
  by_cases hz : evalCut S J t = 0
  · rw [if_pos hz] at h
    exact ⟨fun lt => False.elim (by omega), fun ne => (ne hz).elim⟩
  · rw [if_neg hz] at h
    exact ⟨fun _ => hz, fun _ => by omega⟩

theorem diff_eq_zero_iff (p q : Cell) (t : D) :
    diff p q t = 0 ↔ evalCut p.diag (absent q.root t) t = 0 ∧
      evalCut q.diag (absent p.root t) t = 0 := by
  constructor
  · intro hz
    constructor
    · apply LinearMap.ext
      intro u
      simpa [diff, evalCut] using LinearMap.congr_fun hz (u,0)
    · apply LinearMap.ext
      intro v
      simpa [diff, evalCut] using LinearMap.congr_fun hz (0,v)
  · rintro ⟨hu,hv⟩
    apply LinearMap.ext
    rintro ⟨u,v⟩
    change evalCut _ _ _ u - evalCut _ _ _ v = 0
    rw [hu,hv]
    simp

end BR.SC
