import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

variable (k : Type u) [CommRing k]

def IsLocalToricFormTrans : Prop := ∀ (K' : Type u) [Field K'] [Algebra k K'] (π₁ π' : IdealSheaf k K') (B₀ R₁ R' : Subalgebra k K') (G G₁ : Set K'),
  R₁ ≤ R' → (∀ x, IsUnitIn R₁ x → IsUnitIn R' x) → IsLocalToricForm B₀ G π₁ R₁ → (∀ g ∈ G₁, ∃ u χ, IsUnitIn R₁ u ∧ χ ∈ laurentMonomials G ∧ g = u * χ) →
  IsLocalToricForm R₁ G₁ π' R' → IsLocalToricForm B₀ G π' R'

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
