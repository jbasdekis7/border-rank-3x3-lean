import BRGenericApprox
import BRLimits

open Filter Topology

namespace BR

open OMA.S_aist_border_rank_3x3_matrix_multiplication

theorem exists_tensorFeasible_seq (h : HasBorderRankLE 16) :
    ∃ (v : ℕ → T) (e : ℕ → Triple),
      Tendsto v atTop (𝓝 matMul) ∧ ∀ n, TensorFeasible (v n) (e n) := by
  obtain ⟨a, b, c, hI, hlim⟩ := Generic.factors_seq le_rfl h
  refine ⟨_, fun n => Generic.planes (a n) (b n) (c n), hlim, ?_⟩
  intro n
  exact ⟨Generic.ranks_of_indepPair (hI n).1,
    Generic.ranks_of_indepPair (hI n).2.1,
    Generic.ranks_of_indepPair (hI n).2.2.1, Generic.joint_of_indep (hI n)⟩

theorem feasible_of_borderRankLE (h : HasBorderRankLE 16) : ∃ e : Triple, Feasible e := by
  obtain ⟨v, e, hv, he⟩ := exists_tensorFeasible_seq h
  exact exists_feasible_of_tendsto hv he

end BR
