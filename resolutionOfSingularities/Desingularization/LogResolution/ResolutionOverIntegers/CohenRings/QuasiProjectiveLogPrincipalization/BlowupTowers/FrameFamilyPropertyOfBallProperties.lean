import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FrameFamilyProperty
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonStableModelTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LongTowerChainPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FamilyExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionAtEveryLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLiftForAllFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionOfLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerStart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorAtLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.FrameEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LeafStepAtEveryLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialPowersOfLogRatio
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.InvariantChartUnion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallEquality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallPropertiesOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StablePullbackOfAdmissibleExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogStepTowerEnd
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LogBlowupCompositionOfLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncLocusHomogeneousOfFrobeniusLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem frameFamilyProperty_of_ballProperties (hFN : FiniteNormalization Λ) (hGO : LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hTPZ : LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ tb) (hTP : LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ tb) (hIsLogBlowupTransOfGoodOverBase : LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ tb)
    (hTG : LogRegularToricCharts.RadiusTorsorIsLogRegular Λ tb) (hRTI : LogRegularToricCharts.ExistsRadiusTorsorFrame Λ tb) (hME : LogRegularToricCharts.ExistsMinimalMonomialExpansion Λ tb) (hPZ : LogRegularToricCharts.MinimalExpansionPersists Λ tb)
    (hSn : LogRegularToricCharts.SncLocusOpen Λ tb) (hSN : LogRegularToricCharts.ExistsBasicOpenIsSncAt Λ tb) (hLa : IsEquivariantOfStableOnBlowup Λ) (hLa' : IsEquivariantOfStableOnEquivariantBlowup Λ) (hLb : EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) (hE : EquivariantOpenExtendsToStable Λ)
    (hD2 : RadiusTorsorLifts.EquivariantTorusQuotientOfRadiusTorsor Λ) (hEQ : MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ tb) (hD3 : TorsorBlowupDescendsToLogBlowup Λ tb) (hTor : MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red sb tb φb)
    (hSeenMonomially : SeenMonomiallyOfCommonOpen Λ tb) (hWin : WindowPropositionWithoutLevelIdeals Λ p κ red sb tb φb) (hPassesToCube : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToCube Λ) (hPassesToRadiusTorsor : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor Λ)
    (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall Λ p κ red sb tb φb) (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red sb tb φb) (hZ : ExistsZariskiChartAt Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hRS : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hBI : BallProperties Λ p κ red sb tb φb) (hTL : RadiusTorsorAtLevel.ExistsUniformLiftToRadiusTorsor Λ)
    (hBallOfFrobeniusLift : FrobeniusLiftBase Λ p κ red sb tb φb → ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O), BoundedSeminormsArePullbacks V κ →
      ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), F.p = p → BoundaryContainsParameters F tb →
        (∀ R ∈ F.X, IsPrincipalAt F.π R) → UnitBallUnderBlowup.InUnitBallOfConstNormOnBallOfSubset V tb F) :
    BaseGermHasFamilyExtension Λ p κ red sb tb φb := by
  intro hD
  have := hD.isDomain
  have := hD.noeth
  have := hD.charZero
  have : Fact (NormalizationFinite Λ) := ⟨BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN⟩
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD
  have hN := BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hD hFN
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN
  have hPt := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hD
  have hRadiusTorsorOverSncDomain := radiusTorsorOverSncDomain_of_radiusTorsorIsLogRegular Λ p κ red sb tb φb hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) hV hM (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hD) (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hD hFN) hI hN hTG
  have hT0 := torsorCondition_of_passesToRadiusTorsor Λ p κ red sb tb φb hB hV hI hN (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hD hFN) hPt hM hTP hPassesToRadiusTorsor hRadiusTorsorOverSncDomain
    (existsLiftToRadiusTorsor_of_radiusTorsorIsLogRegular Λ p κ red sb tb φb hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) hV hM (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hD) (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hD hFN) hI hN hPt hTG)
  have hNormBlowupCompOnRadiusTorsor := normalizedBlowupCompOnRadiusTorsor_of_isLogBlowupTrans hD hFN hIsLogBlowupTransOfGoodOverBase hRadiusTorsorOverSncDomain
  have hPS := seenOfLogBlowup_of_minimalExpansionPersists hB hV hI hN hM hGO hME hPZ
  have := baseProperty_of_frobeniusLiftBase hD hFN
  have hPQ := pullToExtensionIsAdmissible Λ
  have hUp := PullToExtensionStability.stablePullbackToRadiusTorsor_of_pullToExtensionIsAdmissible Λ p κ red sb tb φb hPQ
  have hG1 := hasStableExtensionAtEveryLevel_of_extendsToStable Λ p κ red sb tb φb hE
  have hInst := towerPropertiesAtRadiusTorsor_of_existsCommonStableModel Λ p κ red sb tb φb hFN hT0 hRadiusTorsorOverSncDomain hG1 hUp hLa hLb hD2 hTor hRTI hD3
    (CommonStableModel.existsCommonStableModelOverOpen_of_selfLiftForAllFrames Λ p κ red sb tb φb hFN hRS (selfLiftForAllFrames_of_chartPointExtendsAlongChartMap Λ p κ red sb tb φb hZ hX))
  have hEK := equivariancePreservedOnRadiusTorsors_of_frames Λ p κ red sb tb φb (equivariancePreservedOnFrames_of_modelsAndLogBlowups Λ p κ red sb tb φb hLa' hLb)
  have hS := StableExtensionAtLevel.of_hasStableExtensionAtLevel_of_logRegularLocusOpen hFN (hasStableStepAtEveryLevel Λ p κ red sb tb φb hFN hTPZ hGO hIsLogBlowupTransOfGoodOverBase hSeenMonomially hE hLa hLb) hG1 hEQ
    (logBlowupCompEqLogBlowup_of_logRegularLocusOpen Λ hIsLogBlowupTransOfGoodOverBase hGO) (principalLocusHomogeneous_of_logGeometryFoundations Λ) hGO hLa hLb
  have hSt := towerStartExists Λ p κ red sb tb φb hFN hInst hEQ hTL (RadiusTorsorExistence.seenOnCommonLogResolution Λ hB hV hI hN hM hPt hME hPZ)
    (radiusQuotientIsUnitOverTorsor hD) (radiusTorsorDominatesBase hD) hPQ (fun _ _ _ _ V => existsBoundaryPowLeOnRadiusTorsor Λ V tb)
    (RadiusTorsorExistence.existsRadiusTorsorAtLevel_of_finiteNormalization Λ p κ red sb tb φb hFN hRTI (JacobianCriterion.SncLeaves.RadiusTorsorFrame.CubeQuasiProjectivity.nonemptyQuasiProjectiveData_of_frobeniusLiftBase hD hFN) hPassesToCube hPassesToRadiusTorsor) hUp hEK hRadiusTorsorOverSncDomain hNormBlowupCompOnRadiusTorsor
  have hStep := towerStepExists_of_unitBallEq_of_sncLocusOpen Λ p κ red sb tb φb hFN hM2 hWin hEQ hInst hEK (stablePullbackToOpenOfModel_of_radiusTorsor Λ p κ red sb tb φb hFN hUp hPQ)
    (hasStableExtensionOnRadiusTorsor_of_extendsToStable Λ p κ red sb tb φb hE) (openMoveKeepsCenterOnRadiusTorsor Λ p κ red sb tb φb) (existsMonomialPowersOfLogRatio_of_stablePullback Λ p κ red sb tb φb hFN hUp) hSn
    (JacobianCriterion.SncLocus.sncLocusIsHomogeneous_of_frobeniusLiftBase hD hFN hSN) fun _ O _ _ _ V hBoundedSeminormsArePullbacks => unitBallEqOfBlowupAgreement_of_unitBallEqChartBallOne Λ V fun K _ _ _ j F hp hsc hπ =>
      ⟨unitBallEqChartBallOne_of_existsChartLiftAtCenter hD hX F hp hsc hCM (existsChartLiftAtCenter_of_chartPointExtendsAlongChartMap hZ hX V F), hBallOfFrobeniusLift hD O V hBoundedSeminormsArePullbacks K j F hp hsc hπ⟩
  have hEnd := LongTowerPrincipalization.principalizationOfLongTower_of_chainProperties Λ p κ red sb tb φb hFN hM2 (dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red sb tb φb hFN) hInst (logStepTowerEndCondition Λ p κ red sb tb φb hBI hLa' hLb) hEQ hPQ
    (radiusTorsorDominatesBase hD) (radiusQuotientIsUnitOverTorsor hD) (existsCenterInDescent hD hFN) hNormBlowupCompOnRadiusTorsor fun _ _ _ _ Vp =>
      constOnUnitBallOfRadiusTorsor Λ Vp tb hPt hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) hV hM (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hD) (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN) hI hN
  exact baseGermHasFamilyExtension_of_existsDominatingIdeals (existsDominatingIdealsOnCubeTower_of_tower Λ p κ red sb tb φb hFN hS hSt hStep hEnd hPS) hD

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
