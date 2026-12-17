import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DominatingIdealOnSphere
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BoundaryPowerOnRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SeenOfLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LeaflessFamilyExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.DescentOnTorusFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormalizedBlowupComposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.StableExtensionOnTorusFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.InvariantIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LiftToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorCondition
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem parameters_lt_one : RadiusIdealNormLtOne Λ tb :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW _ hP => BallSeminorm.untiltIdealNorm_lt_one_of_mem_boundaryPoints hW hP

theorem frameFamilyProperty_of_ballAndLogChart (hFN : FiniteNormalization Λ) (hGO : LogRegularToricCharts.LogRegularLocusOpen Λ tb) (hTPZ : LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase Λ tb) (hTP : LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ tb) (hIsLogBlowupTransOfGoodOverBase : LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase Λ tb)
    (hTG : LogRegularToricCharts.RadiusTorsorIsLogRegular Λ tb) (hRTI : LogRegularToricCharts.ExistsRadiusTorsorFrame Λ tb) (hME : LogRegularToricCharts.ExistsMinimalMonomialExpansion Λ tb) (hPZ : LogRegularToricCharts.MinimalExpansionPersists Λ tb)
    (hOf : SeminormPointLiftsToUntiltPoint Λ tb κ p) (hEQ : MonomialHullDescent.ExistsSncBlowupsCentringDominatedPoints Λ tb) (hD3 : TorsorBlowupDescendsToLogBlowup Λ tb) (hTor : MonomialChartLogRegularity.RadiusTorsorBlowupIsLogRegular Λ p red sb tb φb)
    (hWP : TorusWindowPropositionWithoutLevelIdeals Λ p κ red sb tb φb) (hPassesToRadiusTorsor : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor Λ) (hM2 : MonomialNormOnUnitBall.MonomialNormLeSupOnUnitBall Λ p κ red sb tb φb)
    (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red sb tb φb) (hZ : ExistsZariskiChartAt Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hRS : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ)
    (hBallProperties : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (O : Type u) [CommRing O]
      [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), StandardUntiltHypotheses Λ p κ red sb tb φb F Vp →
        InUnitBallOfConstNormOnBall Vp tb F ∧ ExistsLogLiftChartPair Vp tb F) :
    NormSphereGermHasLeaflessFamilyExtension Λ p κ red sb tb φb := by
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
  have hRadiusTorsorOverSncDomain := radiusTorsorOverSncDomain_of_radiusTorsorIsLogRegular Λ p κ red sb tb φb hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) hV hM (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hD)
    (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hD hFN) hI hN hTG
  have hT0 := torsorCondition_of_passesToRadiusTorsor Λ p κ red sb tb φb hB hV hI hN (BlowupFoundationsOfFrobeniusLift.normalizedBlowupCalculus Λ hD hFN) hPt hM hTP hPassesToRadiusTorsor hRadiusTorsorOverSncDomain
    (existsLiftToRadiusTorsor_of_radiusTorsorIsLogRegular Λ p κ red sb tb φb hB (BlowupFoundationsOfFrobeniusLift.gradingProperties Λ hD) hV hM (BlowupFoundationsOfFrobeniusLift.krullDomainProperty Λ hD)
      (BlowupFoundationsOfFrobeniusLift.normalizationFinite Λ hD hFN) (BlowupFoundationsOfFrobeniusLift.normalizationInvariant Λ hD hFN) hI hN hPt hTG)
  have hNormBlowupCompOnRadiusTorsor := normalizedBlowupCompOnRadiusTorsor_of_isLogBlowupTrans hD hFN hIsLogBlowupTransOfGoodOverBase hRadiusTorsorOverSncDomain
  have hPS := seenOfLogBlowup_of_minimalExpansionPersists hB hV hI hN hM hGO hME hPZ
  have hG1 := stableExtensionOnTorusFrames Λ p κ red sb tb φb
  exact normSphereGermHasLeaflessFamilyExtension_of_dominatingIdeal (existsDominatingIdealOnSphereOfInvertible_of_seenOfLogBlowup hFN hGO hOf hEQ hWP hG1
    (logRegularStepOnTorusFrames Λ p κ red sb tb φb hFN hTPZ hGO hIsLogBlowupTransOfGoodOverBase) hT0 (existsBlowupTowerOnTorusFrames hFN)
    (principalAtTowerTopOnTorusFrames hFN hOf hZ hX parameters_lt_one) (constancyPreservedOnTorusFrames hFN hCM hZ hX hRS hBallProperties)
    (descentOnTorusFrames_of_stableExtensionOnTorusFrames hFN hTor hG1)
    (invariantIdeals_stableUnderPullback Λ p κ red sb tb φb hFN) hRTI hD3 (pullToExtensionIsAdmissible Λ) hPS hNormBlowupCompOnRadiusTorsor hM2
    fun _ _ _ _ Vp => existsBoundaryPowLeOnRadiusTorsor Λ Vp tb) hD

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
