import BRJoin
import BRMatch
import BRWedgeCounts
import BRFiniteFilter
import GridClassification
import BRBorel
import BRActionGrid
import BRGenericRoot

namespace BR

private theorem realized_of_fixed {E : Plane} (h : GoodPair E) (hf : Grid.Fixed E) :
    ∃ f, Realizes E f := by
  obtain ⟨m⟩ := Grid.necessary hf h
  let a := fun i k => (m.point i k).1
  let b := fun i k => (m.point i k).2
  have ha : 16 ≤ FG.total false m.grid := calc
    16 ≤ Module.finrank ℂ (prolongA E) := h.2.2.1
    _ = Module.finrank ℂ (LinearMap.ker (Wedge.mapA E)) := (Wedge.kerEquivA E).finrank_eq.symm
    _ = SC.countA (Match.physical m.grid) :=
      (congrArg (fun S : Plane => Module.finrank ℂ (LinearMap.ker (Wedge.mapA S)))
        m.plane_eq).trans (Wedge.finrank_kerA _ a b m.valid)
    _ = _ := Match.countA _
  have hb : 16 ≤ FG.total true m.grid := calc
    16 ≤ Module.finrank ℂ (prolongB E) := h.2.2.2
    _ = Module.finrank ℂ (LinearMap.ker (Wedge.mapB E)) := (Wedge.kerEquivB E).finrank_eq.symm
    _ = SC.countB (Match.physical m.grid) :=
      (congrArg (fun S : Plane => Module.finrank ℂ (LinearMap.ker (Wedge.mapB S)))
        m.plane_eq).trans (Wedge.finrank_kerB _ a b m.valid)
    _ = _ := Match.countB _
  obtain ⟨f, hg⟩ := FG.classify m.grid m.admissible ha hb
  refine ⟨f, ?_⟩
  have he : E = SC.gridPlane (fun i k => SC.codeCell (Match.physical (FG.candidate f) i k)
      (a i k) (b i k)) := hg ▸ m.plane_eq
  rw [he]
  exact Match.realizes (a := a) (b := b) (by simpa only [← hg] using m.valid)

theorem lower : ¬ OMA.S_aist_border_rank_3x3_matrix_multiplication.HasBorderRankLE 16 := by
  intro h
  obtain ⟨e, he, fixed⟩ := exists_borel_fixed (feasible_of_borderRankLE h)
  obtain ⟨hab, hbc, hca⟩ := Act.triple_gridFixed (e := e)
    (fun n i t => (fixed n).2 i t) (fun n i j hij t => (fixed n).1 i j hij t)
  exact not_feasible_of_realizes (realized_of_fixed he.1 hab)
    (realized_of_fixed he.2.1 hbc) (realized_of_fixed he.2.2.1 hca) he

end BR
