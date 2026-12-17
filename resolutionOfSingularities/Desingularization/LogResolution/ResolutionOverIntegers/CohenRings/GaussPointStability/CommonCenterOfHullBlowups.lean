import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullBlowupPrincipality
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialHullBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RegularLogBlowupPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialBoundOfPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent
universe u

variable (k : Type u) [CommRing k] {mm : ℕ} (t : Fin mm → k)

theorem existsCommonCenterOfHullBlowups_of_hullContainedInSpan (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hNV : NormalizedBlowupIsVariety k) (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k)
    (hLG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup k t) (hHD : MonomialHullContainedInDominatingSpan k t) : ExistsCommonCenterOfHullBlowups k t := by
  have hPS1 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter.principalAtCenterOfMonomialHullBlowup_of_modelProperties k hB hV hI hN hP hM hM3 hPQ
  have hBallIn := ballInclusion_of_hullDomination k t hB hV hI hN hP hM hM3 hPQ hHD
  have hBlowBall := logBlowupDescent_of_hullDomination k t hV hN hP hM3 hPQ hHD
  have hMonomialBoundOnBlowup := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups.monomialBoundOnBlowupOfPrincipal_of_logRegularPrincipal k t hV hI hN hP hM hLG
  have hPairDom := principalCentersDominate_of_monomialHullContainedInDominatingSpan k t hB hV hI hN hP hM hM3 hPQ hHD
  exact pairPoint_of_ballInclusion_and_blowupBall k t hM3 hPQ hNV hPS1 hBallIn hBlowBall hMonomialBoundOnBlowup hPairDom

theorem existsSncBlowupsCentringDominatedPoints_of_refiningCommonOpens (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k)
    (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hNV : NormalizedBlowupIsVariety k) (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k)
    (hLG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularPrincipalOfNormalizedBlowup k t) (hHD : MonomialHullContainedInDominatingSpan k t) (hPush : BlowupOfInvariantOpenIsOpenInModel k) (hCO : BlowupIntersectionIsCommonOpen k)
    (hEQo : ExistsSncBlowupsRefiningCommonOpens k t) : ExistsSncBlowupsCentringDominatedPoints k t := by
  have hPair := existsCommonCenterOfHullBlowups_of_hullContainedInSpan k t hB hV hI hN hP hM hNV hM3 hPQ hLG hHD
  exact existsCommonLogBlowup_of_pairPoint k t hM3 hPQ hPush hCO hPair hEQo

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CommonCenterOfHullBlowups
