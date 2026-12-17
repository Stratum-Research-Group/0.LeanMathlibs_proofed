import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClosingPropertiesOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MinimalMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatDimensionFormula
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem toricChartIsLogRegular_of_flatOfFlatModRegularElement (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ToricChartIsLogRegular Λ :=
  toricChartIsLogRegular_of_regularOfFlatFormallyEtale Λ hL hFE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat

theorem existsMinimalMonomialExpansion_of_existsToricChart (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hL : FlatOfFlatModRegularElement.{u})
    (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ExistsMinimalMonomialExpansion Λ t :=
  ChartAxioms.minimalExponentOfChartAxioms Λ p κ red e m s t φ hB (chartAxioms_of_frobeniusLiftBase hB) hE (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hFE)

theorem isLogBlowupTransOfGoodOverBase_of_contractMonomialSpan (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hCM : ContractMonomialSpanOfBlowup Λ t)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : IsLogBlowupTransOfGoodOverBase Λ t :=
  LogResolutionFromFiniteNormalization.isLogBlowupTransOfGoodOverBase_of_normalizationFinite (StarSubdivisionOfLocalToricStructure.normalizationFinite_of_frobeniusLiftBase hB) hB (existsMinimalMonomialExpansion_of_existsToricChart hB hE hL hFE) hCM

theorem toricPrincipalizationOfGoodOverBase_of_contractMonomialSpan (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ToricPrincipalizationOfGoodOverBase Λ t :=
  StarSubdivisionOfToricChart.toricPrincipalizationOfGoodOverBase_of_toricChart hB hE (toricChartIsLogRegular_of_flatOfFlatModRegularElement hL hFE) (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hFE) hToricBaseChange
    (isLogBlowupTransOfGoodOverBase_of_contractMonomialSpan hB hE hCM hL hFE)

theorem blowupFoundationsAndToricResolution_of_contractMonomialSpan (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupFoundationsAndToricResolution Λ t :=
  StarSubdivisionOfToricChart.blowupFoundationsAndToricResolution_of_toricChart hB hE (toricChartIsLogRegular_of_flatOfFlatModRegularElement hL hFE) (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hFE) hToricBaseChange
    (isLogBlowupTransOfGoodOverBase_of_contractMonomialSpan hB hE hCM hL hFE)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
