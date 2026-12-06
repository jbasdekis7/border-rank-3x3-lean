import BRCore
import CoordinateData

namespace BR

def flags (f : Fin 8) (i k : D) : Nat :=
  (BorderCoordinateData.planes >>> (11 * (9 * f.val + 3 * i.val + (2 - k.val)))) % 2048

def Realizes (E : Plane) (f : Fin 8) : Prop :=
  ∀ w ∈ E,
    (∀ i k j h : D, j ≠ h → (flags f i k).testBit (3 * h.val + j.val) = false →
      w (i,j) (h,k) = 0) ∧
    (∀ (i k : D) (j : Fin 2), (flags f i k).testBit (9 + j.val) = true →
      w (i,j.castSucc) (j.castSucc,k) = w (i,j.succ) (j.succ,k))

end BR
