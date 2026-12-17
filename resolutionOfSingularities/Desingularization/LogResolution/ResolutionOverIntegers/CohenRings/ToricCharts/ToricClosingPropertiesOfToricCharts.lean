import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfMonomialSpanContraction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogBlowupPointLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SncNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularityOfCube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RadiusTorsorLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SeenMonomiallyTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularLocusHomogeneity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.LogBlowupLogRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem existsLogRegularNeighborhood_of_existsToricChartOfPrincipal (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hL : FlatOfFlatModRegularElement.{u})
    (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t :=
  ChartAxioms.existsLogRegularNeighborhoodOfChartAxioms Λ p κ red e m s t φ hB (chartAxioms_of_frobeniusLiftBase hB) hE (toricChartIsLogRegular_of_flatOfFlatModRegularElement hL hFE)

theorem existsBasicOpenIsSncAt_of_existsToricChartOfPrincipal (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hL : FlatOfFlatModRegularElement.{u})
    (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ExistsBasicOpenIsSncAt Λ t :=
  ChartAxioms.sncNeighborhoodOfChartAxioms_of_flat_of_formallyEtale Λ hL hFE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat p κ red e m s t φ hB hE
    (toricChartKrullDimEq_of_flat_of_formallyEtale hL hFE Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ringKrullDim_eq_add_closedFiber_of_flat) (toricChartBoundaryQuotientIsRegular_of_formallyEtale hFE)

theorem logRegularPrincipalOfNormalizedBlowup_of_existsToricChart (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : LogRegularPrincipalOfNormalizedBlowup Λ t :=
  LogRegularNormalizedBlowup.logRegularPrincipalOfNormalizedBlowup_of_logBlowupPoint (chartAxioms_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase (StarSubdivisionOfLocalToricStructure.normalizationFinite_of_frobeniusLiftBase hB) hB)
    (ChartAxioms.isLogRegular_logBlowupPoint_of_goodChart Λ p κ red e m s t φ hB (chartAxioms_of_frobeniusLiftBase hB) hE (toricChartIsLogRegular_of_flatOfFlatModRegularElement hL hFE) hToricBaseChange)

theorem logRegularLocusHomogeneous_of_existsToricChartOfPrincipal (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : LogRegularLocusHomogeneous Λ t :=
  LogResolutionFromFiniteNormalization.logRegularLocusHomogeneous_of_normalizationFinite (StarSubdivisionOfLocalToricStructure.normalizationFinite_of_frobeniusLiftBase hB) hB hE hToricBaseChange (toricChartIsLogRegular_of_flatOfFlatModRegularElement hL hFE)
    (existsLogRegularNeighborhood_of_existsToricChartOfPrincipal hB hE hL hFE)

theorem toricClosingProperties_of_contractMonomialSpan (hB : FrobeniusLiftBase Λ p κ red s t φ) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ)
    (hCM : ContractMonomialSpanOfBlowup Λ t) (hL : FlatOfFlatModRegularElement.{u}) (hFE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ToricClosingProperties Λ t :=
  have hNF : NormalizationFinite Λ := StarSubdivisionOfLocalToricStructure.normalizationFinite_of_frobeniusLiftBase hB
  have hG : ToricChartIsLogRegular Λ := toricChartIsLogRegular_of_flatOfFlatModRegularElement hL hFE
  have hMin : ExistsMinimalMonomialExpansion Λ t := existsMinimalMonomialExpansion_of_existsToricChart hB hE hL hFE
  have hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t := existsLogRegularNeighborhood_of_existsToricChartOfPrincipal hB hE hL hFE
  have hLogRegPrincipal : LogRegularPrincipalOfNormalizedBlowup Λ t := logRegularPrincipalOfNormalizedBlowup_of_existsToricChart hB hE hToricBaseChange hL hFE
  LogResolutionFromFiniteNormalization.toricHypotheses_of_normalizationFinite hNF hB hCM hMin (toricPrincipalizationOfGoodOverBase_of_contractMonomialSpan hB hE hToricBaseChange hCM hL hFE) hLogRegPrincipal
    (LogResolutionFromFiniteNormalization.radiusTorsorIsLogRegular_of_normalizationFinite hNF hB hE hG hToricBaseChange) (LogResolutionFromFiniteNormalization.logRegularOfCube_of_normalizationFinite hNF hB hE hG hToricBaseChange)
    (existsBasicOpenIsSncAt_of_existsToricChartOfPrincipal hB hE hL hFE) hGN
    (logRegularLocusHomogeneous_of_existsToricChartOfPrincipal hB hE hToricBaseChange hL hFE) (LogResolutionFromFiniteNormalization.seenMonomiallyTrans_of_normalizationFinite hNF hB hGN hLogRegPrincipal hMin hCM)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionFromFlatSpread
