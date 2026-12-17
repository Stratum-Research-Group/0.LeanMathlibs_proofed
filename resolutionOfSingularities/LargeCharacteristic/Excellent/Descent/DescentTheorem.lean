import LargeCharacteristic.Descent.InvariantOfLocalRing
import LargeCharacteristic.Excellent.Descent.Induction

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem descentUpTo (g : Gauge (d + 2)) (hg : g.Good p) (n : ℕ) : DescentUpTo k d g n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro O _ _ _ _ hO hdim
    exact descentAt_of_lower g hg n ih hO hdim

theorem descentAt (g : Gauge (d + 2)) (hg : g.Good p) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] (hO : ExcLocal k d O) : DescentAt g O :=
  descentUpTo g hg (d + 1) O hO hO.dim_le

end Descent

end LargeCharacteristic.Excellent

end
