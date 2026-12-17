import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SncLogResolutionReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CubeAndRadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.OpennessOfLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricResolutionPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupComm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionTube
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorDegreeZeroGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorOneMemPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem monomialIdealInvariant (hB : FrobeniusLiftBase Λ p κ red s t φ) : MonomialIdealInvariant Λ :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdealInvariant (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (krullDomainProperty_of_frobeniusLiftBase hB)

theorem minimalExpansionPersists (hCM : ContractMonomialSpanOfBlowup Λ t) : MinimalExpansionPersists Λ t := minimalExpansionPersists_of_contractMonomialSpanOfBlowup t hCM

theorem existsPersistentMinimalExpansion_of_contractMonomialSpan (hMin : ExistsMinimalMonomialExpansion Λ t) (hCM : ContractMonomialSpanOfBlowup Λ t) : ExistsPersistentMinimalExpansion Λ t :=
  existsPersistentMinimalExpansion_of_minimalExpansionPersists t hMin (minimalExpansionPersists_of_contractMonomialSpanOfBlowup t hCM)

theorem isLogBlowupTransOfGoodOverBase_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hMin : ExistsMinimalMonomialExpansion Λ t) (hCM : ContractMonomialSpanOfBlowup Λ t) :
    IsLogBlowupTransOfGoodOverBase Λ t :=
  isLogBlowupTransOfGoodOverBase_of_existsPersistentMinimalExpansion t (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) (extensionByClosure_of_frobeniusLiftBase hB) (blowupBlowupEqBlowupMul_of_frobeniusLiftBase hNF hB)
    (existsPersistentMinimalExpansion_of_contractMonomialSpan hMin hCM)

theorem existsNormalizedBlowupCompEq_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hMin : ExistsMinimalMonomialExpansion Λ t) (hCM : ContractMonomialSpanOfBlowup Λ t) :
    ExistsNormalizedBlowupCompEq Λ t :=
  existsNormalizedBlowupCompEq_of_isLogBlowupTransOfGoodOverBase t (varietyProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (isLogBlowupTransOfGoodOverBase_of_normalizationFinite hNF hB hMin hCM) (monomialIdealInvariant hB)

theorem existsSncLogResolution_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hTP : ToricPrincipalizationOfGoodOverBase Λ t) : ExistsSncLogResolution Λ t :=
  existsSncLogResolution_of_toricPrincipalizationOfGoodOverBase t (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) hTP (monomialIdealInvariant hB)

theorem toricResolutionOfPrincipalBoundary_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hTP : ToricPrincipalizationOfGoodOverBase Λ t) : ToricResolutionOfPrincipalBoundary Λ t :=
  toricResolutionOfPrincipalBoundary_of_toricPrincipalization t (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) hTP (monomialIdealInvariant hB)

theorem existsCubeFrame_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hCG : LogRegularOfCube Λ t) : ExistsCubeFrame Λ t :=
  have hX : ToricExtensionIsVariety Λ := toricExtensionIsVariety_of_properties Λ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB)
  existsCubeFrame_of_logRegularOfCube Λ t (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (toricExtensionGradingExists Λ) (toricExtensionDominatesUnique Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB)) hX
    (toricExtensionPreservesIdeals Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) hX) (toricExtensionGoodOfPullUnit_of_varietyProperties Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB))
    (toricExtensionTubeEq_of_toricExtensionIsVariety Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (valuativePointProperties_of_frobeniusLiftBase hB) hX)
    (toricExtensionBlowupComm_of_toricExtensionIsVariety Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (idealSheafProperties_of_frobeniusLiftBase hB) (normalizedBlowupProperties_of_frobeniusLiftBase hNF hB) hX) hCG

theorem existsRadiusTorsorFrame_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hTG : RadiusTorsorIsLogRegular Λ t) : ExistsRadiusTorsorFrame Λ t :=
  existsRadiusTorsorFrame_of_radiusTorsorIsLogRegular Λ t (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (valuativePointProperties_of_frobeniusLiftBase hB) hNF (normalizationInvariant_of_frobeniusLiftBase hNF hB) (gradingProperties_of_frobeniusLiftBase hB)
    (toricExtensionGradingExists Λ) (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty Λ (chartAxioms_of_frobeniusLiftBase hB) (krullDomainProperty_of_frobeniusLiftBase hB))
    (radiusTorsorIsVariety_of_krullDomainProperty Λ (chartAxioms_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (krullDomainProperty_of_frobeniusLiftBase hB) hNF)
    (radiusTorsorPullbackIdealDegreeZeroGenerated_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) (gradingProperties_of_frobeniusLiftBase hB) hNF (normalizationInvariant_of_frobeniusLiftBase hNF hB) (idealSheafProperties_of_frobeniusLiftBase hB))
    (radiusTorsorGoodOfOneMemPullbackIdeal_of_chartAxioms Λ (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) hNF) hTG

theorem sncLocusOpen_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSN : ExistsBasicOpenIsSncAt Λ t) : SncLocusOpen Λ t :=
  sncLocusOpen_of_existsBasicOpenIsSncAt t (chartAxioms_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) hSN

theorem logRegularPrincipalLocusOpen_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) : LogRegularPrincipalLocusOpen Λ t :=
  logRegularPrincipalLocusOpen_of_existsNeighborhood t (chartAxioms_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) hGN

theorem logRegularLocusOpen_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hSN : ExistsBasicOpenIsSncAt Λ t) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t)
    (hGI : LogRegularLocusHomogeneous Λ t) : LogRegularLocusOpen Λ t :=
  logRegularLocusOpen_of_existsBasicOpenIsSncAt t (chartAxioms_of_frobeniusLiftBase hB) (modelProperties_of_frobeniusLiftBase hNF hB) hSN hGN hGI

theorem toricHypotheses_of_normalizationFinite (hNF : NormalizationFinite Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hCM : ContractMonomialSpanOfBlowup Λ t) (hMin : ExistsMinimalMonomialExpansion Λ t)
    (hTP : ToricPrincipalizationOfGoodOverBase Λ t) (hLogRegPrincipal : LogRegularPrincipalOfNormalizedBlowup Λ t) (hTG : RadiusTorsorIsLogRegular Λ t) (hCG : LogRegularOfCube Λ t) (hSN : ExistsBasicOpenIsSncAt Λ t)
    (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) (hGI : LogRegularLocusHomogeneous Λ t) (hPT : SeenMonomiallyTransOfContainsParameters Λ t) : ToricClosingProperties Λ t where
  goodInv := hGI
  goodOpen := logRegularLocusOpen_of_normalizationFinite hNF hB hSN hGN hGI
  exists_monomial_admissibleIdeal := toricResolutionOfPrincipalBoundary_of_normalizationFinite hNF hB hTP
  logComp := existsNormalizedBlowupCompEq_of_normalizationFinite hNF hB hMin hCM
  isLogBlowupTransOfGoodOverBase := isLogBlowupTransOfGoodOverBase_of_normalizationFinite hNF hB hMin hCM
  exists_snc_logResolution := existsSncLogResolution_of_normalizationFinite hNF hB hTP
  isLogRegularPrincipal_normalizedBlowup := hLogRegPrincipal
  existsMinimalMonomialExpansion := hMin
  existsPersistentMinimalExpansion := existsPersistentMinimalExpansion_of_contractMonomialSpan hMin hCM
  minimalExpansionPersists := minimalExpansionPersists hCM
  radiusTorsorOfIdeals_isLogRegular := hTG
  radiusTorsorI := existsRadiusTorsorFrame_of_normalizationFinite hNF hB hTG
  isLogRegular_cube := hCG
  existsCubeFrame := existsCubeFrame_of_normalizationFinite hNF hB hCG
  goodPOpen := logRegularPrincipalLocusOpen_of_normalizationFinite hNF hB hGN
  sncOpen := sncLocusOpen_of_normalizationFinite hNF hB hSN
  sncNbhd := hSN
  psTransGen := hPT

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
