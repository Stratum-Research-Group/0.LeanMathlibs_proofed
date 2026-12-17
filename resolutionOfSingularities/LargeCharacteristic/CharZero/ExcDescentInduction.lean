import LargeCharacteristic.Excellent.Descent.DescentTheorem
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.ExcDescentLowerDimension
import LargeCharacteristic.CharZero.ExcDescentCentreExtension

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent

namespace LargeCharacteristic.CharZero

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

theorem descentAt_of_lower (g : Gauge (d + 2)) (hg : GoodLarge g) (n : ℕ)
    (hIH : ∀ m : ℕ, m < n → Excellent.Descent.DescentUpTo k d g m) (hO : Excellent.ExcLocal k d O)
    (hdim : ringKrullDim O ≤ (n : WithBot ℕ∞)) : DescentAt g O :=
  CharZero.centreExtension_descentAt_of_lower g hg n hIH hO hdim

theorem descentUpTo (g : Gauge (d + 2)) (hg : GoodLarge g) (n : ℕ) :
    Excellent.Descent.DescentUpTo k d g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro O _ _ _ _ hO hdim
    exact CharZero.descentAt_of_lower g hg n ih hO hdim

theorem descentAt (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O) :
    DescentAt g O :=
  CharZero.descentUpTo g hg (d + 1) O hO hO.dim_le

end LargeCharacteristic.CharZero

end
