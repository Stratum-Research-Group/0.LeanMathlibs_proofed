import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionEqualization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.PrincipalizationData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace LongTowerPrincipalization

variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb mt : ℕ} (sb : Fin eb → k) (t : Fin mt → k) (φ : k →+* k)

theorem principalizationOfLongTower_of_chainProperties (hFN : FiniteNormalization k) (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall k p κ red sb t φ) (hδ : DimAddPDegreeDescendsAllFrames k p κ red sb t φ)
    (hInst : RadiusTorsorTower.TowerPropertiesAtRadiusTorsor k p κ red sb t φ) (hInE : RadiusTorsorTower.ChainPropertiesOnCubeTower k p κ red sb t φ)
    (hEQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints k t) (hPQ : TorusFrameHypotheses.PullToExtensionIsAdmissible k) (hTO : TorusFrameHypotheses.RadiusTorsorDominatesBase k) (hUU : TorusFrameHypotheses.RadiusQuotientIsUnitOverTorsor k)
    (hCD : TorusFrameHypotheses.ExistsCenterInDescent k) (hLC : TorusFrameHypotheses.NormalizedBlowupCompOnRadiusTorsor k t)
    (hConstOnUnitBall : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), TorusFrameHypotheses.ConstOnUnitBallOfRadiusTorsor k Vp t) :
    RadiusTorsorTower.PrincipalizationOfLongTower k p κ red sb t φ := by
  intro hBR K _ _ _ O _ _ _ V B T hAx hGV hOK i n s₀ I ψn ψd s Dn Dd a' a U₀ U m₀ e₀ e Vl Ol r₀ D M lift mt' L d x
    hs₀ hI' hψn hψd hs hDn hDd ha hU0L hUL hPS0 hPSl hlgU hLD hC hSW hL hx0 hxL hxdec hInv hStep
  obtain ⟨-, -, hDescentFromRadiusTorsor, -, hDescentOpenInLogBlowup⟩ := hInst hBR K O V B T hAx hGV hOK i r₀ D
  obtain ⟨hT4, hT5, hEKX⟩ := hInE hBR K O V B T hAx hGV hOK i r₀ D
  have hAC := hGV.1
  have hBoundedSeminormsArePullbacks := hGV.2.1
  have hCy := hGV.2.2.1
  have hBE := hGV.2.2.2.2 i (T.Kf i) (T.X' i)
  have hBE₂ := hGV.2.2.2.2 (i + 1) D.K₂ D.X2
  have hEK := hEKX hAC
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  have hT1 := radiusHypothesisPersists_of_chartAxioms D.X2.F (RadiusTorsorTower.torsorOpenMoves D V t) (RadiusTorsorTower.IsTorsorEquivariant D V t) (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR)
    (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN) (BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN) (hδ hBR D.K₂ (i + 1) D.X2.F (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) hOK.2.1 D.X2))
  have hRefinedDescentSpaces : TowerLeafDescent.ExistsRefinedDescentSpaces D V t s₀ I ψn ψd m₀ Dn Dd a' U₀ U lift := by
    rcases (d L).W0.eq_empty_or_nonempty with h | h
    · exact TowerLeafDescent.principalizationData_of_emptyLevel D V (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) (BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN) hPQ hT4 hEK hAC hBoundedSeminormsArePullbacks hI' ha
        (fun l w hw hlg => (hlgU l w hw hlg).1) hC hL hInv hStep h
    · exact TowerLeafDescent.of_stableLogStepSequence D V (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hBR) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties k hBR hFN) (BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties k hBR) (BlowupFoundationsOfFrobeniusLift.untiltPointHasSeminorm k hBR) hEQ hPQ
        (constOnUnitBallOfDominatedByMonomials k V t (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hBR hFN)) (dominatedByMonomialsOfConstOnUnitBall_of_frobeniusLiftBase hBR hM2 V hAC hBoundedSeminormsArePullbacks) hOK
        (constantOfPrincipal_of_normalizedBlowupVariety k V t (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety k hBR hFN)) (hConstOnUnitBall O V) hTO hLC hT4 hT5 hT1 hEK hDescentOpenInLogBlowup hCy hAC hBoundedSeminormsArePullbacks hBE₂ hs₀ hI' hU0L hLD hC hSW
        hL hxL hInv hStep h
  exact TowerLeafDescent.leafDomainConditions_of_principalizationData D V (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hBR) (BlowupFoundationsOfFrobeniusLift.varietyProperties k hBR) (BlowupFoundationsOfFrobeniusLift.modelProperties k hBR hFN) hUU hCD hDescentFromRadiusTorsor hAC hBoundedSeminormsArePullbacks hBE hC.1 hs₀ hI' hs hC.2.1 hRefinedDescentSpaces

end LongTowerPrincipalization
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
