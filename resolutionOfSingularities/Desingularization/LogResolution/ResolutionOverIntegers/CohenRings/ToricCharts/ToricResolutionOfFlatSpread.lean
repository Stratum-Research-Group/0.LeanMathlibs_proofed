import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndToricLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLiftOfFlatRelativelyPerfect
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

theorem existsToricLiftOfFlatRelativelyPerfect : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p :=
  fun p _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricLiftRelativelyPerfect.existsToricLiftOfFlatRelativelyPerfect.{u} p

theorem existsToricChartOfPrincipal_of_flatSpread {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ) :
    ExistsToricChartOfPrincipal Λ :=
  existsToricChartOfPrincipal_of_flatSpread_of_toricLift hSp existsToricLiftOfFlatRelativelyPerfect.{u}

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsBasicOpenIsSncAt_of_flatSpread (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ) :
    ExistsBasicOpenIsSncAt Λ t :=
  existsBasicOpenIsSncAt_of_flatSpread_of_toricLift hB hSp existsToricLiftOfFlatRelativelyPerfect.{u}

theorem toricPrincipalizationOfGoodOverBase_of_flatSpread (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ) :
    ToricPrincipalizationOfGoodOverBase Λ t :=
  toricPrincipalizationOfGoodOverBase_of_flatSpread_of_toricLift hB hSp existsToricLiftOfFlatRelativelyPerfect.{u}

theorem blowupFoundationsAndToricResolution_of_flatSpread (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  blowupFoundationsAndToricResolution_of_flatSpread_of_toricLift hB hSp existsToricLiftOfFlatRelativelyPerfect.{u}

theorem toricClosingProperties_of_flatSpread (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ) :
    ToricClosingProperties Λ t :=
  toricClosingProperties_of_flatSpread_of_toricLift hB hSp existsToricLiftOfFlatRelativelyPerfect.{u}

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
