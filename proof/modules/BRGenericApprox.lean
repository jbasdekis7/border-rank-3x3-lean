import BRGenericGrid

open Filter Set Topology

namespace BR.Generic

open OMA.S_aist_border_rank_3x3_matrix_multiplication

noncomputable def tensor (a b c : Family) : T := ∑ l : L, cube a b c l

theorem tensor_apply (a b c : Family) (p q r : I) :
    tensor a b c p q r = ∑ l : L, a l p * b l q * c l r := by
  simp [tensor, cube, Finset.sum_apply]

noncomputable def plane (a b : Family) : Plane := Submodule.span ℂ (Set.range (pair a b))

noncomputable def planes (a b c : Family) : Triple := ⟨plane a b, plane b c, plane c a⟩

private theorem pair_mem (a b : Family) (l : L) : pair a b l ∈ plane a b :=
  Submodule.subset_span (Set.mem_range_self l)

private theorem cube_last (a b c : Family) (l : L) (r : I) :
    (fun p q => cube a b c l p q r) ∈ plane a b := by
  convert (plane a b).smul_mem (c l r) (pair_mem a b l) using 1
  funext p q
  exact mul_comm _ _

private theorem cube_prolongA (a b : Family) (l : L) :
    cube a b a l ∈ prolongA (plane a b) := by
  refine ⟨cube_last a b a l, ?_⟩
  intro p q r
  dsimp [cube]
  ac_rfl

private theorem cube_prolongB (a b : Family) (l : L) :
    cube a b b l ∈ prolongB (plane a b) := by
  refine ⟨cube_last a b b l, ?_⟩
  intro p q r
  dsimp [cube]
  ac_rfl

private theorem cube_joint (a b c : Family) (l : L) :
    cube a b c l ∈ joint (plane a b) (plane b c) (plane c a) := by
  refine ⟨cube_last a b c l, ?_, ?_⟩
  · intro p
    simpa only [cube, mul_assoc, mul_comm, mul_left_comm] using cube_last b c a l p
  · intro q
    simpa only [cube, mul_assoc, mul_comm, mul_left_comm] using cube_last c a b l q

private theorem dim_at_least {v : L → T} {W : Submodule ℂ T} (hi : LinearIndependent ℂ v)
    (hm : ∀ l, v l ∈ W) : 16 ≤ Module.finrank ℂ W := by
  have h : Submodule.span ℂ (Set.range v) ≤ W :=
    Submodule.span_le.mpr fun _ ⟨i, hi'⟩ => hi' ▸ hm i
  simpa only [finrank_span_eq_card hi, Fintype.card_fin] using Submodule.finrank_mono h

theorem ranks_of_indepPair {a b : Family} (h : IndepPair a b) :
    Module.finrank ℂ (plane a b) = 16 ∧
      16 ≤ Module.finrank ℂ (prolongA (plane a b)) ∧
      16 ≤ Module.finrank ℂ (prolongB (plane a b)) := by
  refine ⟨?_, dim_at_least h.2.1 (cube_prolongA a b), dim_at_least h.2.2 (cube_prolongB a b)⟩
  unfold plane
  rw [finrank_span_eq_card (b := pair a b) h.1, Fintype.card_fin]

theorem joint_of_indep {a b c : Family} (h : Indep a b c) :
    16 ≤ Module.finrank ℂ (joint (plane a b) (plane b c) (plane c a)) ∧
      tensor a b c ∈ joint (plane a b) (plane b c) (plane c a) :=
  ⟨dim_at_least h.2.2.2 (cube_joint a b c),
    Submodule.sum_mem _ fun l _ => cube_joint a b c l⟩

private theorem tensor_curve (a b c : Family) :
    Continuous fun z : ℂ => tensor (varyA a z) (varyB b z) (varyC c z) := by
  refine continuous_pi fun p => continuous_pi fun q => continuous_pi fun r => ?_
  simp only [tensor_apply, varyA, varyB, varyC, along]
  fun_prop

private theorem perturb_one (a b c : Family) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < ε ∧ Indep (varyA a z) (varyB b z) (varyC c z) ∧
      dist (tensor (varyA a z) (varyB b z) (varyC c z)) (tensor a b c) < ε := by
  have ht := (tensor_curve a b c).continuousAt (x := (0 : ℂ))
  have hlim : Tendsto (fun z : ℂ => tensor (varyA a z) (varyB b z) (varyC c z))
      (𝓝[≠] 0) (𝓝 (tensor a b c)) := by
    simpa only [varyA, varyB, varyC, along_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
  have hdist := Metric.tendsto_nhds.mp hlim ε hε
  have hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  have hsmall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z‖ < ε := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (t := {(0 : ℂ)}ᶜ)
      (Metric.ball_mem_nhds (0 : ℂ) hε)] with z hz
    simpa only [dist_zero_right] using Metric.mem_ball.mp hz
  exact (hn.and (hsmall.and ((indep_near_origin a b c).and hdist))).exists

theorem pad_rankLE {k r : ℕ} (hkr : k ≤ r) : RankLE k ⊆ RankLE r := by
  induction hkr with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    refine ih.trans ?_
    rintro t ⟨a, b, c, h⟩
    refine ⟨Fin.cons 0 a, Fin.cons 0 b, Fin.cons 0 c, ?_⟩
    intro p q s
    rw [Fin.sum_univ_succ]
    simpa using h p q s

theorem factors_seq {k : ℕ} (hk : k ≤ 16) (h : HasBorderRankLE k) :
    ∃ a b c : ℕ → Family, (∀ n, Indep (a n) (b n) (c n)) ∧
      Tendsto (fun n => tensor (a n) (b n) (c n)) atTop (𝓝 matMul) := by
  have h16 : HasBorderRankLE 16 := closure_mono (pad_rankLE hk) h
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp h16
  change ∀ n, ∃ a b c : Family, ∀ p q r, t n p q r = ∑ l : L, a l p * b l q * c l r at ht
  choose a b c heq using ht
  have ht' (n : ℕ) : t n = tensor (a n) (b n) (c n) := by
    funext p q r
    rw [tensor_apply]
    exact heq n p q r
  choose z _ _ hI hdist using fun n =>
    perturb_one (a n) (b n) (c n) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => varyA (a n) (z n), fun n => varyB (b n) (z n),
    fun n => varyC (c n) (z n), hI, hlim.congr_dist ?_⟩
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  simpa only [ht' n, dist_comm] using (hdist n).le

end BR.Generic
