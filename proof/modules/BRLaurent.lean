import Mathlib

namespace BR

open Bornology Filter Matrix Polynomial Set Topology

abbrev frameSpan {ι : Type*} {r : ℕ} (A : Matrix ι (Fin r) ℂ) :
    Submodule ℂ (ι → ℂ) := Submodule.span ℂ (Set.range A.col)

structure FrameLimit {ι : Type*} {r : ℕ} (F : ℂ → Matrix ι (Fin r) ℂ) where
  V : Matrix ι (Fin r) ℂ
  U : ℂ → Matrix ι (Fin r) ℂ
  p : Fin r → ι
  pivot : V.submatrix p id = 1
  limit : Tendsto U (cobounded ℂ) (𝓝 V)
  regular : ∀ᶠ z in cobounded ℂ, (U z).submatrix p id = 1 ∧ frameSpan (U z) = frameSpan (F z)

theorem affineNat_cobounded (a b : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => a * (n : ℂ) + b) atTop (cobounded ℂ) := by
  have hn : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (tendsto_add_const_cobounded b).comp ((Filter.tendsto_mul_left_cobounded ha).comp hn)

theorem FrameLimit.affine {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) (a b : ℂ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => L.U (a * n + b)) atTop (𝓝 L.V) ∧
      ∀ᶠ n : ℕ in atTop, (L.U (a * n + b)).submatrix L.p id = 1 ∧
        frameSpan (L.U (a * n + b)) = frameSpan (F (a * n + b)) := by
  exact ⟨L.limit.comp (affineNat_cobounded a b ha), (affineNat_cobounded a b ha).eventually L.regular⟩

theorem FrameLimit.inv_zero {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : Tendsto (fun t : ℂ => L.U t⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 L.V) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), (L.U t⁻¹).submatrix L.p id = 1 ∧
        frameSpan (L.U t⁻¹) = frameSpan (F t⁻¹) := by
  exact ⟨L.limit.comp Filter.tendsto_inv₀_nhdsNE_zero, Filter.tendsto_inv₀_nhdsNE_zero.eventually L.regular⟩

private theorem pivot_indep {ι : Type*} {r : ℕ} {A : Matrix ι (Fin r) ℂ} {p : Fin r → ι}
    (hp : A.submatrix p id = 1) : LinearIndependent ℂ A.col := by
  apply Matrix.mulVec_injective_iff.mp
  intro x y h
  have e := congrArg (fun v : ι → ℂ => v ∘ p) h
  change (A.submatrix p id) *ᵥ x = (A.submatrix p id) *ᵥ y at e
  simpa only [hp, Matrix.one_mulVec] using e

theorem FrameLimit.independent {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : LinearIndependent ℂ L.V.col := pivot_indep L.pivot

theorem FrameLimit.finrank {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : Module.finrank ℂ (frameSpan L.V) = r := by
  simpa only [Fintype.card_fin] using finrank_span_eq_card L.independent

theorem FrameLimit.rank {ι : Type*} {r : ℕ} {F : ℂ → Matrix ι (Fin r) ℂ}
    (L : FrameLimit F) : L.V.rank = r := L.V.rank_eq_finrank_span_cols.trans L.finrank

private theorem poly_ratio_limit (P Q : Polynomial ℂ) (h : P.degree ≤ Q.degree) :
    Tendsto (fun z : ℂ => P.eval z / Q.eval z) (cobounded ℂ)
      (𝓝 (if P.degree < Q.degree then 0 else P.leadingCoeff / Q.leadingCoeff)) := by
  split_ifs with hlt
  · exact (Polynomial.isLittleO_cobounded_of_degree_lt hlt).tendsto_div_nhds_zero
  · have hd : P.natDegree = Q.natDegree := Polynomial.natDegree_eq_of_degree_eq (le_antisymm h (le_of_not_gt hlt))
    apply ((Polynomial.isEquivalent_cobounded_leading_monomial (P := P)).div
      (Polynomial.isEquivalent_cobounded_leading_monomial (P := Q))).symm.tendsto_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    exact (mul_div_mul_right P.leadingCoeff Q.leadingCoeff (pow_ne_zero Q.natDegree hz) : _).symm.trans
      (by simp only [hd, Pi.div_apply])

private theorem independent_minor {ι : Type*} [Fintype ι] {r : ℕ} (A : Matrix ι (Fin r) ℂ)
    (h : LinearIndependent ℂ A.col) : ∃ p : Fin r → ι, (A.submatrix p id).det ≠ 0 := by
  classical
  have hd : Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) = r := by
    rw [← A.rank_eq_finrank_span_row, A.rank_eq_finrank_span_cols, finrank_span_eq_card h, Fintype.card_fin]
  have rows := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range A.row)
  rw [hd] at rows
  obtain ⟨f, hf, _, hi⟩ := rows
  choose p hp using hf
  refine ⟨p, Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_row ?_)⟩
  have eq : (A.submatrix p id).row = f := funext hp
  rwa [eq]

private theorem cramer_row_ratio {ι : Type*} {r : ℕ} (A : Matrix ι (Fin r) ℂ)
    (p : Fin r → ι) (i : ι) (j : Fin r) (hn : (A.submatrix p id).det ≠ 0) :
    (A * (A.submatrix p id)⁻¹) i j =
      (A.submatrix (Function.update p j i) id).det / (A.submatrix p id).det := by
  let B := A.submatrix p id
  have h := congrFun (B.det_smul_inv_vecMul_eq_cramer_transpose (A i) (isUnit_iff_ne_zero.mpr hn)) j
  rw [Matrix.cramer_transpose_apply] at h
  change B.det * (A * B⁻¹) i j = (B.updateRow j (A i)).det at h
  have eq : B.updateRow j (A i) = A.submatrix (Function.update p j i) id := by
    ext u k
    by_cases hu : u = j
    · subst u
      simp [Matrix.submatrix_apply]
    · simp [B, Matrix.updateRow_ne hu, Function.update_of_ne hu, Matrix.submatrix_apply]
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans (h.trans (congrArg Matrix.det eq)))

private theorem normalized_span {ι : Type*} {r : ℕ} (A : Matrix ι (Fin r) ℂ)
    (p : Fin r → ι) (h : (A.submatrix p id).det ≠ 0) :
    frameSpan (A * (A.submatrix p id)⁻¹) = frameSpan A := by
  let B := A.submatrix p id
  change Submodule.span _ _ = Submodule.span _ _
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, Matrix.mulVecLin_mul]
  apply LinearMap.range_comp_of_range_eq_top
  exact LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B⁻¹).mpr (B.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h))))

theorem polyFrameLimit {ι : Type*} [Fintype ι] {r : ℕ} (X : Matrix ι (Fin r) (Polynomial ℂ))
    (z₀ : ℂ) (ind : LinearIndependent ℂ (X.map (Polynomial.eval z₀)).col) :
    Nonempty (FrameLimit (fun z => X.map (Polynomial.eval z))) := by
  classical
  let D (q : Fin r → ι) := (X.submatrix q id).det
  have ev (q : Fin r → ι) (z : ℂ) : (D q).eval z = ((X.map (Polynomial.eval z)).submatrix q id).det :=
    (Polynomial.evalRingHom z).map_det _
  obtain ⟨p₀, hp₀⟩ := independent_minor _ ind
  have hn₀ : D p₀ ≠ 0 := by
    intro e
    apply hp₀
    rw [← ev, e, Polynomial.eval_zero]
  let : Nonempty (Fin r → ι) := ⟨p₀⟩
  obtain ⟨p, hmax⟩ := Finite.exists_max (fun q => (D q).degree)
  have hn : D p ≠ 0 := by
    intro e
    apply hn₀
    exact Polynomial.degree_eq_bot.mp (le_bot_iff.mp (by simpa only [e, Polynomial.degree_zero] using hmax p₀))
  let N (i : ι) (j : Fin r) := D (Function.update p j i)
  let U (z : ℂ) : Matrix ι (Fin r) ℂ := fun i j => (N i j).eval z / (D p).eval z
  let V : Matrix ι (Fin r) ℂ := fun i j =>
    if (N i j).degree < (D p).degree then 0 else (N i j).leadingCoeff / (D p).leadingCoeff
  have ht : Tendsto U (cobounded ℂ) (𝓝 V) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => poly_ratio_limit _ _ (hmax _)
  have he : ∀ᶠ z in cobounded ℂ, ¬(D p).IsRoot z :=
    (Polynomial.eventually_cofinite_not_isRoot hn).filter_mono (Bornology.le_cofinite ℂ)
  have hr : ∀ᶠ z in cobounded ℂ, (U z).submatrix p id = 1 ∧
      frameSpan (U z) = frameSpan (X.map (Polynomial.eval z)) := by
    filter_upwards [he] with z hz
    let A := X.map (Polynomial.eval z)
    let B := A.submatrix p id
    have hb : B.det ≠ 0 := by
      change ((X.map (Polynomial.eval z)).submatrix p id).det ≠ 0
      rw [← ev]
      exact hz
    have hu : U z = A * B⁻¹ := by
      ext i j
      exact ((cramer_row_ratio A p i j hb).trans (by rw [← ev, ← ev])).symm
    rw [hu]
    exact ⟨(show (A * B⁻¹).submatrix p id = B * B⁻¹ from rfl).trans
      (B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb)), normalized_span A p hb⟩
  refine ⟨⟨V, U, p, ?_, ht, hr⟩⟩
  ext i j
  have hentry := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht (p i)) j
  apply tendsto_nhds_unique hentry
  apply tendsto_const_nhds.congr'
  exact hr.mono fun z hz => (congrFun (congrFun hz.1 i) j).symm

end BR
