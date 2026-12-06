import BRWedge
import SCScalar

namespace BR.Wedge

theorem finrank_kerA (g : D → D → SC.Code) (a b : D → D → ℂ)
    (hv : ∀ i k, SC.Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (LinearMap.ker (mapA (SC.gridPlane (fun i k =>
      SC.codeCell (g i k) (a i k) (b i k))))) = SC.countA g :=
  (kerEquivA _).finrank_eq.trans (SC.finrank_prolongA g a b hv)

theorem finrank_kerB (g : D → D → SC.Code) (a b : D → D → ℂ)
    (hv : ∀ i k, SC.Valid (g i k) (a i k) (b i k)) :
    Module.finrank ℂ (LinearMap.ker (mapB (SC.gridPlane (fun i k =>
      SC.codeCell (g i k) (a i k) (b i k))))) = SC.countB g :=
  (kerEquivB _).finrank_eq.trans (SC.finrank_prolongB g a b hv)

end BR.Wedge
