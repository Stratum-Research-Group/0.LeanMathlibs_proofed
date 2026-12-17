import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicCompletionRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AppendZeroRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RelativelyPerfectFormallyEtale
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

theorem toricChartBaseChange_of_isLocalRing {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] : ToricChartBaseChange Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChange Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u}

theorem toricChartBaseChangeRelations_of_isLocalRing {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] : ToricChartBaseChangeRelations Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChangeRelations Λ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u}

theorem existsToricChartOfPrincipal_of_flatSpread_of_toricLift {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) : ExistsToricChartOfPrincipal Λ :=
  existsToricChartOfPrincipal_of_flatSpread_of_adicCompletion hSp hFL Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u}

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
  [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsBasicOpenIsSncAt_of_flatSpread_of_toricLift (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) :
    ExistsBasicOpenIsSncAt Λ t :=
  existsBasicOpenIsSncAt_of_flatSpread_of_adicCompletion hB hSp hFL CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u}

theorem toricPrincipalizationOfGoodOverBase_of_flatSpread_of_toricLift (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) :
    ToricPrincipalizationOfGoodOverBase Λ t :=
  toricPrincipalizationOfGoodOverBase_of_flatSpread_of_adicCompletion hB hSp hFL CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} (toricChartBaseChange_of_isLocalRing (Λ := Λ))
    (toricChartBaseChangeRelations_of_isLocalRing (Λ := Λ))

theorem blowupFoundationsAndToricResolution_of_flatSpread_of_toricLift (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  blowupFoundationsAndToricResolution_of_flatSpread_of_adicCompletion hB hSp hFL CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} (toricChartBaseChange_of_isLocalRing (Λ := Λ))
    (toricChartBaseChangeRelations_of_isLocalRing (Λ := Λ))

theorem toricClosingProperties_of_flatSpread_of_toricLift (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) :
    ToricClosingProperties Λ t :=
  toricClosingProperties_of_flatSpread_of_adicCompletion hB hSp hFL CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} (toricChartBaseChange_of_isLocalRing (Λ := Λ))
    (toricChartBaseChangeRelations_of_isLocalRing (Λ := Λ))

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
