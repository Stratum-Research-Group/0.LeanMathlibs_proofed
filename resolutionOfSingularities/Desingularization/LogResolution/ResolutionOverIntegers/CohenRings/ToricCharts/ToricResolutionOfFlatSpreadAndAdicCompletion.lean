import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClosingPropertiesOfBaseChangeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPairOfLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogCoordinatesToricPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.LocalFlatnessCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.RegularOfFlatFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FiberwiseFlatness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FormallyEtaleModNilpotent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsToricChartOfPrincipal_of_flatSpread_of_adicCompletion (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ) (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p)
    (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p) : ExistsToricChartOfPrincipal Λ :=
  existsToricChartOfPrincipal_of_existsToricPair Λ
    (ToricPairFromLogCoordinates.existsToricPairOfLogCoordinates_of_logRegularFlatSpread Λ hSp Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatOverBaseAndFiber.{0, 0, u} hFL hCR Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u})

theorem toricChartIsLogRegular_via_flatCriteria : ToricChartIsLogRegular Λ :=
  toricChartIsLogRegular_of_flatOfFlatModRegularElement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}

theorem existsBasicOpenIsSncAt_of_flatSpread_of_adicCompletion (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p) :
    ExistsBasicOpenIsSncAt Λ t :=
  existsBasicOpenIsSncAt_of_existsToricChartOfPrincipal hB (existsToricChartOfPrincipal_of_flatSpread_of_adicCompletion hSp hFL hCR) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u} Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}

theorem toricPrincipalizationOfGoodOverBase_of_flatSpread_of_adicCompletion (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p)
    (hToricBaseChange : ToricChartBaseChange Λ) (hBC : ToricChartBaseChangeRelations Λ) : ToricPrincipalizationOfGoodOverBase Λ t :=
  toricPrincipalizationOfGoodOverBase_of_baseChangeRelations hB (existsToricChartOfPrincipal_of_flatSpread_of_adicCompletion hSp hFL hCR) hToricBaseChange hBC Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}

theorem blowupFoundationsAndToricResolution_of_flatSpread_of_adicCompletion (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p)
    (hToricBaseChange : ToricChartBaseChange Λ) (hBC : ToricChartBaseChangeRelations Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  blowupFoundationsAndToricResolution_of_baseChangeRelations hB (existsToricChartOfPrincipal_of_flatSpread_of_adicCompletion hSp hFL hCR) hToricBaseChange hBC Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}

theorem toricClosingProperties_of_flatSpread_of_adicCompletion (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSp : ToricPairFromLogCoordinates.LogRegularFlatSpread Λ)
    (hFL : ∀ (p : ℕ) [Fact p.Prime], ExistsToricLiftOfFlatRelativelyPerfect.{u} p) (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p)
    (hToricBaseChange : ToricChartBaseChange Λ) (hBC : ToricChartBaseChangeRelations Λ) : ToricClosingProperties Λ t :=
  toricClosingProperties_of_baseChangeRelations hB (existsToricChartOfPrincipal_of_flatSpread_of_adicCompletion hSp hFL hCR) hToricBaseChange hBC Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.regularOfFlatFormallyEtaleOverRegular.{0, u}

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
