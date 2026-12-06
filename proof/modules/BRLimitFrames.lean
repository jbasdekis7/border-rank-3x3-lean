import BRCore

open Filter Set Topology
open scoped InnerProductSpace

namespace BR

theorem exists_compact_frames (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (r : ℕ) :
    ∃ K : Set (Fin r → V), IsCompact K ∧ (∀ v ∈ K, LinearIndependent ℂ v) ∧
      ∀ S : Submodule ℂ V, r ≤ Module.finrank ℂ S → ∃ v ∈ K, ∀ i, v i ∈ S := by
  classical
  let H := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  let g : H ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq H V finrank_euclideanSpace_fin
  let O : Set (Fin r → H) := {u | Orthonormal ℂ u}
  have hc : IsClosed O := by
    have heq : O = ⋂ i, ⋂ j, {u : Fin r → H | ⟪u i, u j⟫_ℂ =
        (if i = j then (1 : ℂ) else 0)} := by
      ext u
      simp [O, orthonormal_iff_ite]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  have hk : IsCompact O := by
    apply (isCompact_pi_infinite (fun _ : Fin r => isCompact_closedBall (0 : H) 1)).of_isClosed_subset hc
    intro u hu i
    simp [Metric.mem_closedBall, dist_zero_right, (show Orthonormal ℂ u from hu).norm_eq_one i]
  let f : (Fin r → H) → (Fin r → V) := fun u => g ∘ u
  have hf : Continuous f := continuous_pi fun i =>
    g.toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply i)
  refine ⟨f '' O, hk.image hf, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (show Orthonormal ℂ u from hu).linearIndependent.map' g.toLinearMap g.ker
  · intro S hS
    let W := S.map g.symm.toLinearMap
    have hW : r ≤ Module.finrank ℂ W := (g.symm.finrank_map_eq S).symm ▸ hS
    let b := stdOrthonormalBasis ℂ W
    let u : Fin r → H := fun i => (b (Fin.castLE hW i)).val
    have hu : Orthonormal ℂ u :=
      (b.orthonormal.comp (Fin.castLE hW) (Fin.castLE_injective hW)).comp_linearIsometry W.subtypeₗᵢ
    refine ⟨f u, ⟨u, hu, rfl⟩, fun i => ?_⟩
    exact (S.mem_map_equiv (e := g.symm)).mp ((b (Fin.castLE hW i)).property)

theorem finrank_le_of_limit_incidence {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {l : Filter α} [l.NeBot] {S : α → Submodule ℂ V} {W : Submodule ℂ V}
    {r : ℕ} (hd : ∀ᶠ t in l, r ≤ Module.finrank ℂ (S t))
    (hm : ∀ (l' : Filter α) [l'.NeBot], l' ≤ l → ∀ {x : α → V} {y : V},
      Tendsto x l' (𝓝 y) → (∀ᶠ t in l', x t ∈ S t) → y ∈ W) :
    r ≤ Module.finrank ℂ W := by
  classical
  obtain ⟨K, hK, hInd, hFrame⟩ := exists_compact_frames V r
  let u (t : α) : Fin r → V :=
    if h : ∃ v ∈ K, ∀ i, v i ∈ S t then h.choose else 0
  have hu : ∀ᶠ t in l, u t ∈ K ∧ ∀ i, u t i ∈ S t := by
    filter_upwards [hd] with t ht
    have h := hFrame (S t) ht
    simpa only [u, dif_pos h] using h.choose_spec
  obtain ⟨v, hv, hcl⟩ := hK.exists_mapClusterPt_of_frequently ((hu.mono fun _ h => h.1).frequently)
  obtain ⟨l', hll, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  have hmem : ∀ i, v i ∈ W := fun i => hm l' hll (tendsto_pi_nhds.mp hlim i)
    ((hu.filter_mono hll).mono fun _ h => h.2 i)
  have hs : Submodule.span ℂ (Set.range v) ≤ W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have heq : r = Module.finrank ℂ (Submodule.span ℂ (Set.range v)) := by
    simpa only [Set.finrank, Fintype.card_fin] using
      linearIndependent_iff_card_eq_finrank_span.mp (hInd v hv)
  exact heq.le.trans (Submodule.finrank_mono hs)

end BR
