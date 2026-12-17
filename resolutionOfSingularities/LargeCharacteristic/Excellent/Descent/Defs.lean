import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Excellent.Defs

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

def DescentUpTo (k : Type u) [Field k] (d : ℕ) {N : ℕ} (g : Gauge N) (n : ℕ) : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O],
    ExcLocal k d O → ringKrullDim O ≤ (n : WithBot ℕ∞) → DescentAt g O

end Descent

end LargeCharacteristic.Excellent

end
