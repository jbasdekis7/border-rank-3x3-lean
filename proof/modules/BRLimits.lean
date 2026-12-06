import BRPlaneLimits
import BRLimitFrames

open Filter Set Topology
open OMA.S_aist_border_rank_3x3_matrix_multiplication

namespace BR

def PairRanks (E : Plane) : Prop :=
  Module.finrank ℂ E = 16 ∧ 16 ≤ Module.finrank ℂ (prolongA E) ∧
    16 ≤ Module.finrank ℂ (prolongB E)

def TensorFeasible (v : T) (e : Triple) : Prop :=
  PairRanks e.ab ∧ PairRanks e.bc ∧ PairRanks e.ca ∧
    16 ≤ Module.finrank ℂ (joint e.ab e.bc e.ca) ∧ v ∈ joint e.ab e.bc e.ca

variable {α : Type*} {l : Filter α}

private theorem tendsto_coord {u : α → T} {v : T} (h : Tendsto u l (𝓝 v)) (p q r : I) :
    Tendsto (fun t => u t p q r) l (𝓝 (v p q r)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h p) q) r

private theorem ab_mem_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v)) (r : I)
    (hu : ∀ᶠ t in l, (fun p q => u t p q r) ∈ E t) : (fun p q => v p q r) ∈ W :=
  h.mem (tendsto_pi_nhds.mpr fun p => tendsto_pi_nhds.mpr fun q => tendsto_coord hv p q r) hu

theorem prolongA_mem_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v)) (hu : ∀ᶠ t in l, u t ∈ prolongA (E t)) :
    v ∈ prolongA W :=
  ⟨fun r => ab_mem_limit h hv r (hu.mono fun _ ht => ht.1 r), fun p q r =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_coord hv p q r) (tendsto_coord hv r q p)
      (hu.mono fun _ ht => ht.2 p q r)⟩

theorem prolongB_mem_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v)) (hu : ∀ᶠ t in l, u t ∈ prolongB (E t)) :
    v ∈ prolongB W :=
  ⟨fun r => ab_mem_limit h hv r (hu.mono fun _ ht => ht.1 r), fun p q r =>
    tendsto_nhds_unique_of_eventuallyEq (tendsto_coord hv p q r) (tendsto_coord hv p r q)
      (hu.mono fun _ ht => ht.2 p q r)⟩

theorem joint_mem_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v))
    (hu : ∀ᶠ t in l, u t ∈ joint (e t).ab (e t).bc (e t).ca) : v ∈ joint w.ab w.bc w.ca :=
  ⟨fun r => ab_mem_limit h.1 hv r (hu.mono fun _ ht => ht.1 r),
    fun p => h.2.1.mem (tendsto_pi_nhds.mpr fun q => tendsto_pi_nhds.mpr fun r =>
      tendsto_coord hv p q r) (hu.mono fun _ ht => ht.2.1 p),
    fun q => h.2.2.mem (tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun p =>
      tendsto_coord hv p q r) (hu.mono fun _ ht => ht.2.2 q)⟩

theorem pairRanks_limit [l.NeBot] {E : α → Plane} {W : Plane} (h : PlaneLimit l E W)
    (hd : ∀ᶠ t in l, PairRanks (E t)) : PairRanks W :=
  ⟨h.finrank,
    finrank_le_of_limit_incidence (hd.mono fun _ ht => ht.2.1)
      (fun _ _ hl _ _ => prolongA_mem_limit (h.mono hl)),
    finrank_le_of_limit_incidence (hd.mono fun _ ht => ht.2.2)
      (fun _ _ hl _ _ => prolongB_mem_limit (h.mono hl))⟩

theorem joint_finrank_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    {r : ℕ} (hd : ∀ᶠ t in l, r ≤ Module.finrank ℂ (joint (e t).ab (e t).bc (e t).ca)) :
    r ≤ Module.finrank ℂ (joint w.ab w.bc w.ca) :=
  finrank_le_of_limit_incidence hd fun _ _ hl _ _ =>
    joint_mem_limit (e := e) (w := w) ⟨h.1.mono hl, h.2.1.mono hl, h.2.2.mono hl⟩

theorem tensorFeasible_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    {u : α → T} {v : T} (hv : Tendsto u l (𝓝 v))
    (he : ∀ᶠ t in l, TensorFeasible (u t) (e t)) : TensorFeasible v w :=
  ⟨pairRanks_limit h.1 (he.mono fun _ ht => ht.1),
    pairRanks_limit h.2.1 (he.mono fun _ ht => ht.2.1),
    pairRanks_limit h.2.2 (he.mono fun _ ht => ht.2.2.1),
    joint_finrank_limit h (he.mono fun _ ht => ht.2.2.2.1),
    joint_mem_limit h hv (he.mono fun _ ht => ht.2.2.2.2)⟩

theorem feasible_iff_tensorFeasible (w : Triple) : Feasible w ↔ TensorFeasible matMul w := by
  have hab (r : I) : (fun p q => matMul p q r) = slice r.2 r.1 := by
    funext p q
    simp only [slice, matMul]
    split_ifs <;> grind
  have hbc (p : I) : (fun q r => matMul p q r) = slice p.2 p.1 := by
    funext q r
    simp only [slice, matMul]
    split_ifs <;> grind
  have hca (q : I) : (fun r p => matMul p q r) = slice q.2 q.1 := by
    funext r p
    simp only [slice, matMul]
    split_ifs <;> grind
  have hj : matMul ∈ joint w.ab w.bc w.ca ↔
      (∀ i k, slice i k ∈ w.ab) ∧ (∀ i k, slice i k ∈ w.bc) ∧ (∀ i k, slice i k ∈ w.ca) := by
    change ((∀ r, (fun p q => matMul p q r) ∈ w.ab) ∧ (∀ p, (fun q r => matMul p q r) ∈ w.bc) ∧
      (∀ q, (fun r p => matMul p q r) ∈ w.ca)) ↔ _
    exact ⟨fun ⟨ha, hb, hc⟩ =>
      ⟨fun i k => (congrArg (· ∈ w.ab) (hab (k, i))).mp (ha (k, i)),
       fun i k => (congrArg (· ∈ w.bc) (hbc (k, i))).mp (hb (k, i)),
       fun i k => (congrArg (· ∈ w.ca) (hca (k, i))).mp (hc (k, i))⟩,
      fun ⟨ha, hb, hc⟩ =>
      ⟨fun r => (congrArg (· ∈ w.ab) (hab r)).mpr (ha r.2 r.1),
       fun p => (congrArg (· ∈ w.bc) (hbc p)).mpr (hb p.2 p.1),
       fun q => (congrArg (· ∈ w.ca) (hca q)).mpr (hc q.2 q.1)⟩⟩
  unfold Feasible GoodPair TensorFeasible PairRanks
  rw [hj]
  tauto

theorem feasible_limit [l.NeBot] {e : α → Triple} {w : Triple} (h : TripleLimit l e w)
    (he : ∀ᶠ t in l, Feasible (e t)) : Feasible w :=
  (feasible_iff_tensorFeasible w).mpr <| tensorFeasible_limit h tendsto_const_nhds
    (he.mono fun t ht => (feasible_iff_tensorFeasible (e t)).mp ht)

theorem exists_subseq_tripleLimit (e : ℕ → Triple)
    (hd : ∀ n, Module.finrank ℂ (e n).ab = 16 ∧ Module.finrank ℂ (e n).bc = 16 ∧
      Module.finrank ℂ (e n).ca = 16) :
    ∃ (w : Triple) (φ : ℕ → ℕ), StrictMono φ ∧ TripleLimit atTop (e ∘ φ) w := by
  obtain ⟨K, hK, hInd, hFrame⟩ := exists_compact_frames P 16
  have rep (S : Plane) (hS : Module.finrank ℂ S = 16) :
      ∃ v ∈ K, S = Submodule.span ℂ (Set.range v) := by
    obtain ⟨v, hv, hs⟩ := hFrame S hS.ge
    refine ⟨v, hv, (Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr hs)) ?_).symm⟩
    have hdim := linearIndependent_iff_card_eq_finrank_span.mp (hInd v hv)
    simpa only [Set.finrank, Fintype.card_fin, hS] using hdim.le
  choose a ha hsa using fun n => rep (e n).ab (hd n).1
  choose b hb hsb using fun n => rep (e n).bc (hd n).2.1
  choose c hc hsc using fun n => rep (e n).ca (hd n).2.2
  let u n := (a n, b n, c n)
  have hu (n : ℕ) : u n ∈ K ×ˢ (K ×ˢ K) := ⟨ha n, hb n, hc n⟩
  obtain ⟨v, hv, φ, hφ, ht⟩ := (hK.prod (hK.prod hK)).tendsto_subseq hu
  have ha' : Tendsto (a ∘ φ) atTop (𝓝 v.1) := (continuous_fst.tendsto v).comp ht
  have hb' : Tendsto (b ∘ φ) atTop (𝓝 v.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto v).comp ht
  have hc' : Tendsto (c ∘ φ) atTop (𝓝 v.2.2) :=
    ((continuous_snd.comp continuous_snd).tendsto v).comp ht
  exact ⟨⟨Submodule.span ℂ (Set.range v.1), Submodule.span ℂ (Set.range v.2.1),
    Submodule.span ℂ (Set.range v.2.2)⟩, φ, hφ,
    ⟨a ∘ φ, v.1, .of_forall fun n => hsa (φ n), rfl, hInd _ hv.1, ha'⟩,
    ⟨b ∘ φ, v.2.1, .of_forall fun n => hsb (φ n), rfl, hInd _ hv.2.1, hb'⟩,
    ⟨c ∘ φ, v.2.2, .of_forall fun n => hsc (φ n), rfl, hInd _ hv.2.2, hc'⟩⟩

theorem exists_subseq_tensorFeasible {v : ℕ → T} {y : T} {e : ℕ → Triple}
    (hv : Tendsto v atTop (𝓝 y)) (he : ∀ n, TensorFeasible (v n) (e n)) :
    ∃ (w : Triple) (φ : ℕ → ℕ), StrictMono φ ∧ TripleLimit atTop (e ∘ φ) w ∧
      Tendsto (v ∘ φ) atTop (𝓝 y) ∧ TensorFeasible y w := by
  obtain ⟨w, φ, hφ, hw⟩ := exists_subseq_tripleLimit e
    (fun n => ⟨(he n).1.1, (he n).2.1.1, (he n).2.2.1.1⟩)
  have ht := hv.comp hφ.tendsto_atTop
  exact ⟨w, φ, hφ, hw, ht, tensorFeasible_limit hw ht (.of_forall fun n => he (φ n))⟩

theorem exists_feasible_of_tendsto {v : ℕ → T} {e : ℕ → Triple}
    (hv : Tendsto v atTop (𝓝 matMul)) (he : ∀ n, TensorFeasible (v n) (e n)) :
    ∃ w : Triple, Feasible w := by
  obtain ⟨w, _, _, _, _, hw⟩ := exists_subseq_tensorFeasible hv he
  exact ⟨w, (feasible_iff_tensorFeasible w).mpr hw⟩

end BR
