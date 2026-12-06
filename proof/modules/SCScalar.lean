import SCDiag
import SCGlobal

namespace BR.SC

local instance (p q : Cell) (t : D) : AddCommGroup (L p q t) := (L p q t).addCommGroup
local instance (p q : Cell) (t : D) : AddCommGroup (matched p q t) := (matched p q t).addCommGroup
local instance (p q : Cell) : AddCommGroup (block p q) := (block p q).addCommGroup
local instance (p : Cell) : AddCommGroup (same p) := (same p).addCommGroup

theorem dimProd (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
    [Module.Finite ℂ M] [Module.Finite ℂ N] :
    Module.finrank ℂ (M × N) = Module.finrank ℂ M + Module.finrank ℂ N :=
  Module.finrank_prod

theorem dimPi {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, Module.Finite ℂ (M i)] :
    Module.finrank ℂ ((i : ι) → M i) = ∑ i, Module.finrank ℂ (M i) :=
  Module.finrank_pi_fintype ℂ

theorem ell_dim {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x) (hq : Law r q y) (t : D) :
    Module.finrank ℂ (L x y t) = ell r p q t := by
  let J := absent y.root t
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := x.diag) (V₂ := J → ℂ)
    (restriction x.diag J)
  rw [hp.proj,hp.dimension] at h
  change rankOn p J + Module.finrank ℂ (L x y t) = _ at h
  have he : J = absent (root r q) t := congrArg (fun z => absent z t) hq.roots
  unfold ell
  rw [← he]
  omega

theorem active_iff {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x) (hq : Law r q y) (t : D) :
    active r p q t = true ↔ evalCut x.diag (absent y.root t) t ≠ 0 := by
  have e := gain_iff (S := x.diag) (absent y.root t) t
  rw [hp.proj,hp.proj] at e
  simpa only [active,hq.roots,decide_eq_true_eq] using e

theorem matched_dim {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x)
    (hq : Law r q y) (t : D) :
    Module.finrank ℂ (matched x y t) = ell r p q t + ell r q p t -
      (if active r p q t || active r q p t then 1 else 0) := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := L x y t × L y x t) (V₂ := ℂ)
    (diff x y t)
  rw [scalar_range_dim (M := L x y t × L y x t) (diff x y t), dimProd (L x y t) (L y x t),
    ell_dim hp hq,ell_dim hq hp] at h
  change _ + Module.finrank ℂ (matched x y t) = _ at h
  have ha := active_iff hp hq t
  have hb := active_iff hq hp t
  have hd : diff x y t = 0 ↔ (active r p q t || active r q p t) = false := by
    rw [diff_eq_zero_iff]
    cases h1 : active r p q t <;> cases h2 : active r q p t <;> simp_all
  by_cases hz : diff x y t = 0
  · rw [if_pos hz] at h
    rw [hd.mp hz]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.sub_zero]
    omega
  · rw [if_neg hz] at h
    have ht : (active r p q t || active r q p t) = true := by
      cases e : (active r p q t || active r q p t) <;> first | rfl | exact (hz (hd.mpr e)).elim
    rw [ht]
    simp only [↓reduceIte]
    omega

theorem sorted_card : ∀ s : Finset D, Fintype.card (Sorted s) = (s.card+1).choose 2 := by decide

theorem same_dim {r : Bool} {p : Code} {x : Cell} (hp : Law r p x) :
    Module.finrank ℂ (same x) = H r p := by
  rw [(sameEquiv x).finrank_eq, dimProd ((h : D) → Sorted (rowSet x.root h) → ℂ) ((t : D) → L x x t)]
  unfold H
  congr 1
  · rw [dimPi]
    apply Finset.sum_congr rfl
    intro h _
    rw [Module.finrank_pi,sorted_card,hp.roots]
  · rw [dimPi]
    exact Finset.sum_congr rfl fun t _ => ell_dim hp hp t

theorem block_dim {r : Bool} {p q : Code} {x y : Cell} (hp : Law r p x) (hq : Law r q y) :
    Module.finrank ℂ (block x y) = cross r p q := by
  rw [(blockEquiv x y).finrank_eq, dimProd (Free x y) ((t : D) → matched x y t)]
  unfold cross
  congr 1
  · rw [dimPi]
    apply Finset.sum_congr rfl
    intro h _
    rw [dimPi]
    simp [hp.roots,hq.roots]
  · rw [dimPi]
    exact Finset.sum_congr rfl fun t _ => matched_dim hp hq t

theorem grid_dim {r : Bool} (g : D → D → Code) (f : D → D → Cell)
    (hf : ∀ i k, Law r (g i k) (f i k)) :
    Module.finrank ℂ (prolongA (gridPlane f)) =
      ∑ k, ((∑ i, H r (g i k)) + ∑ p : Outer, cross r (g p.1.1 k) (g p.1.2 k)) := by
  rw [(gridEquiv f).finrank_eq,dimPi (fun k : D =>
    ((i : D) → same (f i k)) × ((p : Outer) → block (f p.1.1 k) (f p.1.2 k)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [dimProd ((i : D) → same (f i k)) ((p : Outer) → block (f p.1.1 k) (f p.1.2 k)),
    dimPi (fun i : D => ↥(same (f i k))),dimPi (fun p : Outer => ↥(block (f p.1.1 k) (f p.1.2 k)))]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => same_dim (hf i k)
  · exact Finset.sum_congr rfl fun p _ => block_dim (hf p.1.1 k) (hf p.1.2 k)

theorem finrank_prolongA (g : D → D → Code) (a b : D → D → ℂ)
    (v : ∀ i k, Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (prolongA (gridPlane (fun i k => codeCell (g i k) (a i k) (b i k)))) = countA g :=
  grid_dim (r := false) g _ (fun i k => codeLaw false _ _ _ (v i k))

theorem finrank_prolongB (g : D → D → Code) (a b : D → D → ℂ)
    (v : ∀ i k, Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (prolongB (gridPlane (fun i k => codeCell (g i k) (a i k) (b i k)))) = countB g := by
  rw [(transposeEquiv _).finrank_eq]
  exact grid_dim (r := true) (fun k i => g i k) _ (fun k i => codeLaw true _ _ _ (v i k))

end BR.SC
