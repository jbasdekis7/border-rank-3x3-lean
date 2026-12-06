import BRCore

open Filter Set Topology

namespace BR

def PlaneLimit {α : Type*} (l : Filter α) (E : α → Plane) (W : Plane) : Prop :=
  ∃ (u : α → Fin 16 → P) (v : Fin 16 → P),
    (∀ᶠ t in l, E t = Submodule.span ℂ (Set.range (u t))) ∧
    W = Submodule.span ℂ (Set.range v) ∧ LinearIndependent ℂ v ∧ Tendsto u l (𝓝 v)

def TripleLimit {α : Type*} (l : Filter α) (e : α → Triple) (w : Triple) : Prop :=
  PlaneLimit l (fun t => (e t).ab) w.ab ∧ PlaneLimit l (fun t => (e t).bc) w.bc ∧
    PlaneLimit l (fun t => (e t).ca) w.ca

namespace PlaneLimit

variable {α β : Type*} {l : Filter α} {l' : Filter β} {E E' : α → Plane} {W W' : Plane}

theorem finrank (h : PlaneLimit l E W) : Module.finrank ℂ W = 16 := by
  obtain ⟨_, v, _, rfl, hv, _⟩ := h
  simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hv).symm

theorem comp (h : PlaneLimit l E W) {f : β → α} (hf : Tendsto f l' l) :
    PlaneLimit l' (E ∘ f) W := by
  obtain ⟨u, v, hu, hv, hi, ht⟩ := h
  exact ⟨u ∘ f, v, hf.eventually hu, hv, hi, ht.comp hf⟩

theorem mono (h : PlaneLimit l E W) {l₂ : Filter α} (hl : l₂ ≤ l) :
    PlaneLimit l₂ E W := h.comp (tendsto_id.mono_right hl)

theorem congr (h : PlaneLimit l E W) (he : E =ᶠ[l] E') : PlaneLimit l E' W := by
  obtain ⟨u, v, hu, hv, hi, ht⟩ := h
  exact ⟨u, v, he.symm.trans hu, hv, hi, ht⟩

theorem mem [l.NeBot] (h : PlaneLimit l E W) {x : α → P} {y : P}
    (hx : Tendsto x l (𝓝 y)) (hm : ∀ᶠ t in l, x t ∈ E t) : y ∈ W := by
  obtain ⟨u, v, hu, rfl, hv, ht⟩ := h
  by_contra hy
  have hc : Tendsto (fun t => (Fin.cons (x t) (u t) : Fin 17 → P)) l
      (𝓝 (Fin.cons y v : Fin 17 → P)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hx
    · simpa using tendsto_pi_nhds.mp ht j
  have ha := hc.eventually (hv.finCons hy).eventually
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := (ha.and (hu.and hm)).exists
  exact (linearIndependent_finCons.mp ht₁).2 (ht₂ ▸ ht₃)

theorem le [l.NeBot] (h : PlaneLimit l E W) (h' : PlaneLimit l E W') : W ≤ W' := by
  obtain ⟨u, v, hu, rfl, _, ht⟩ := h
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact h'.mem (tendsto_pi_nhds.mp ht i)
    (hu.mono fun t hE => hE.symm ▸ Submodule.subset_span (Set.mem_range_self i))

theorem unique [l.NeBot] (h : PlaneLimit l E W) (h' : PlaneLimit l E W') : W = W' :=
  le_antisymm (h.le h') (h'.le h)

theorem map (h : PlaneLimit l E W) (g : P ≃ₗ[ℂ] P) :
    PlaneLimit l (fun t => (E t).map g.toLinearMap) (W.map g.toLinearMap) := by
  obtain ⟨u, v, hu, rfl, hv, ht⟩ := h
  have hs (a : Fin 16 → P) :
      (Submodule.span ℂ (Set.range a)).map g.toLinearMap =
        Submodule.span ℂ (Set.range (g ∘ a)) := by
    rw [Submodule.map_span, Set.range_comp]
    rfl
  refine ⟨fun t => g ∘ u t, g ∘ v, hu.mono (fun t hE => (congrArg
    (Submodule.map g.toLinearMap) hE).trans (hs (u t))), hs v,
    hv.map' g.toLinearMap g.ker, ?_⟩
  exact tendsto_pi_nhds.mpr fun i =>
    (g.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.mp ht i)

theorem map_eq [l.NeBot] (h : PlaneLimit l E W) (g : P ≃ₗ[ℂ] P)
    (hg : ∀ᶠ t in l, (E t).map g.toLinearMap = E t) : W.map g.toLinearMap = W :=
  ((h.map g).congr hg).unique h

end PlaneLimit

theorem TripleLimit.unique {α : Type*} {l : Filter α} [l.NeBot] {e : α → Triple}
    {w z : Triple} (h : TripleLimit l e w) (h' : TripleLimit l e z) : w = z := by
  cases w
  cases z
  congr 1
  · exact h.1.unique h'.1
  · exact h.2.1.unique h'.2.1
  · exact h.2.2.unique h'.2.2

end BR
