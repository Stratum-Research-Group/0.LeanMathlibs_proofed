import LargeCharacteristic.Descent.GenericData
import LargeCharacteristic.Descent.VertexParts
import LargeCharacteristic.Invariant.Defs

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

def genericInitialLiftU (κ : Type*) [Field κ] (e f : ℕ) :
    MvPowerSeries (Fin f) κ →ₐ[κ] MvPowerSeries (Fin e ⊕ Fin f) κ :=
  MvPowerSeries.substAlgHom (a := fun t => (MvPowerSeries.X (Sum.inr t) : MvPowerSeries (Fin e ⊕ Fin f) κ))
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun t =>
      MvPowerSeries.constantCoeff_X (R := κ) (Sum.inr t))

end Descent

end LargeCharacteristic

end
