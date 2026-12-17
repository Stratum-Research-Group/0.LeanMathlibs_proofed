import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullOfInvariantIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullBlowupPrincipality
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FiniteNormalization.FiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialBoundDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialBoundOfPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CommonCenterOfHullBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RegularLogBlowupPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialIdealExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RefiningCommonOpens
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SequenceEquivalence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GluedSumIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem extension_of_frobeniusLiftBase (hFrobeniusLiftBase : FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hTR : ToricResolutionOfPrincipalBoundary Λ t)
    (hLC : ExistsNormalizedBlowupCompEq Λ t) (hLG : LogRegularPrincipalOfNormalizedBlowup Λ t) : MonomialIdealExtendsFromOpen Λ t :=
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialIdealExtension.monomialIdealExtendsFromOpen_of_toricResolution Λ t (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hFrobeniusLiftBase)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase hNF hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase hNF hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.extensionByClosure_of_frobeniusLiftBase hFrobeniusLiftBase)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.extendByClosureMonomial_of_frobeniusLiftBase hNF hFrobeniusLiftBase) hTR hLC hLG

theorem existsSncBlowupsCentringDominatedPoints_of_frobeniusLiftBase (hFrobeniusLiftBase : FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hTR : ToricResolutionOfPrincipalBoundary Λ t)
    (hLC : ExistsNormalizedBlowupCompEq Λ t) (hLG : LogRegularPrincipalOfNormalizedBlowup Λ t) (hLR : ExistsSncLogResolution Λ t) (hMin : ExistsMinimalMonomialExpansion Λ t) (hPer : MinimalExpansionPersists Λ t) :
    ExistsSncBlowupsCentringDominatedPoints Λ t := by
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  have hB : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hFrobeniusLiftBase
  have hG : GradingProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.gradingProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hV : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hI : IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hN : NormalizedBlowupProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase hNF hFrobeniusLiftBase
  have hN2 : NormalizedBlowupCalculus Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupCalculus_of_frobeniusLiftBase hNF hFrobeniusLiftBase
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase hNF hFrobeniusLiftBase
  have hK : KrullDomainProperty Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.krullDomainProperty_of_frobeniusLiftBase hFrobeniusLiftBase
  have hCG : ExtensionByClosure Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.extensionByClosure_of_frobeniusLiftBase hFrobeniusLiftBase
  have hM4 : ExtendByClosureMonomial Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.extendByClosureMonomial_of_frobeniusLiftBase hNF hFrobeniusLiftBase
  have hMIZ : MonomialIdealInvariant Λ := monomialIdealInvariant hB hG hV hK
  have hM3 : MonomialHullIsCoherentMonomial Λ := monomialHullIsCoherentMonomial_of_monomialIdealInvariant Λ hB hV hI hM hG (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.monomialIdealIntersectColonPrime_of_frobeniusLiftBase hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.monomialExpansionMinimalExponents_of_frobeniusLiftBase hFrobeniusLiftBase) hMIZ
  have hPQ : PullbackIsAdmissibleIdeal Λ := hM.pullbackIdealQuasiCoherent
  have hII : InvariantInter Λ := hG.interInv
  have hNV : NormalizedBlowupIsVariety Λ := hN2.isVariety_normalizedBlowup
  have hHD : MonomialHullContainedInDominatingSpan Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.monomialHullContainedInDominatingSpan_of_persists Λ t hV hN hMin hPer
  have hMonomialExt : MonomialIdealExtendsFromOpen Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialIdealExtension.monomialIdealExtendsFromOpen_of_toricResolution Λ t hB hV hI hM hN hCG hM4 hTR hLC hLG
  have hEQo : ExistsSncBlowupsRefiningCommonOpens Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.RegularLogBlowupPairs.existsSncBlowupsRefiningCommonOpens_of_invariantInter Λ t hB hV hI hN hN2 hPt hM hCG hM4 hLR hLC hMonomialExt hII
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups.existsSncBlowupsCentringDominatedPoints_of_refiningCommonOpens Λ t hB hV hI hN hPt hM hNV hM3 hPQ hLG hHD (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup.blowupOfInvariantOpenIsOpenInModel_of_modelProperties Λ hM hN)
    (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup.blowupIntersectionIsCommonOpen_of_invariantInter Λ hNV hV.openVar hII) hEQo
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

theorem gluingForAllBases_of_logRegularLocusOpen (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hGO : LogRegularLocusOpen Λ t) (hTR : ToricResolutionOfPrincipalBoundary Λ t) (hLR : ExistsSncLogResolution Λ t)
    (hLC : ExistsNormalizedBlowupCompEq Λ t) (hLG : LogRegularPrincipalOfNormalizedBlowup Λ t) (hMin : ExistsMinimalMonomialExpansion Λ t) (hPer : MinimalExpansionPersists Λ t)
    (hLogRegBlowupPoint : IsLogRegularOfLogBlowupPoint Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermGlues Λ p κ red s t φ := by
  intro hFrobeniusLiftBase
  have hNF : NormalizationFinite Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.normalizationFinite_of_finiteNormalization Λ hFN
  have hB : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hFrobeniusLiftBase
  have hG : GradingProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.gradingProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hV : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.varietyProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hI : IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hN : NormalizedBlowupProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupProperties_of_frobeniusLiftBase hNF hFrobeniusLiftBase
  have hN2 : NormalizedBlowupCalculus Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.normalizedBlowupCalculus_of_frobeniusLiftBase hNF hFrobeniusLiftBase
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.valuativePointProperties_of_frobeniusLiftBase hFrobeniusLiftBase
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase hNF hFrobeniusLiftBase
  have hK : KrullDomainProperty Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.krullDomainProperty_of_frobeniusLiftBase hFrobeniusLiftBase
  have hMIZ : MonomialIdealInvariant Λ := monomialIdealInvariant hB hG hV hK
  have hM3 : MonomialHullIsCoherentMonomial Λ := monomialHullIsCoherentMonomial_of_monomialIdealInvariant Λ hB hV hI hM hG (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.monomialIdealIntersectColonPrime_of_frobeniusLiftBase hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.monomialExpansionMinimalExponents_of_frobeniusLiftBase hFrobeniusLiftBase) hMIZ
  have hPQ : PullbackIsAdmissibleIdeal Λ := hM.pullbackIdealQuasiCoherent
  have hHD : MonomialHullContainedInDominatingSpan Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.monomialHullContainedInDominatingSpan_of_persists Λ t hV hN hMin hPer
  have hGB : MonomialBoundDescendsFromLogRegularBlowup Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularBlowupDescent.monomialBoundDescendsFromLogRegularBlowup_of_persists Λ t hV hN hPt hPQ hMin hPer
  have hMonomialBoundOnBlowup : MonomialBoundOnBlowupOfPrincipal Λ t := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups.monomialBoundOnBlowupOfPrincipal_of_logRegularPrincipal Λ t hV hI hN hPt hM hLG
  have hBB : MonomialBoundDescendsFromBlowup Λ t := logBlowupDescent_of_hullDomination Λ t hV hN hPt hM3 hPQ hHD
  have hEQ : ExistsSncBlowupsCentringDominatedPoints Λ t := existsSncBlowupsCentringDominatedPoints_of_frobeniusLiftBase hFrobeniusLiftBase hFN hTR hLC hLG hLR hMin hPer
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.gluingForAllBases_of_sequenceEquivAxioms Λ p κ red s t φ
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.BlowupSequenceEquivalence.sequenceEquivAxioms_of_chartAxioms Λ t hB hV hN hI hPt hM hGO hTR hM3 hPQ hLR hGB hMonomialBoundOnBlowup hBB hEQ)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GluedSumIdeal.gluedSumIdealAgreesOfPrincipalBoundary_of_isLogRegular hB hV hI hN hN2 hPt hM hGO hLogRegBlowupPoint) hFrobeniusLiftBase

theorem normSphereGermGlues_of_toricClosingProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (hT : ToricClosingProperties Λ t) (hLogRegBlowupPoint : IsLogRegularOfLogBlowupPoint Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.NormSphereGermGlues Λ p κ red s t φ :=
  gluingForAllBases_of_logRegularLocusOpen Λ p κ red s t φ hFN hT.goodOpen hT.exists_monomial_admissibleIdeal hT.exists_snc_logResolution hT.logComp hT.isLogRegularPrincipal_normalizedBlowup hT.existsMinimalMonomialExpansion
    hT.minimalExpansionPersists hLogRegBlowupPoint

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
