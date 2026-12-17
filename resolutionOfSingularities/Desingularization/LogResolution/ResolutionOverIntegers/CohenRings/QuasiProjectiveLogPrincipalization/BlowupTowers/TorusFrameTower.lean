import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusFrameHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerTopIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzBoundForTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerLevelConstancy
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BallComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ClosedRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLiftOfChartPointExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {eb mt : ℕ} {sb : Fin eb → Λ} {tb : Fin mt → Λ} {φb : Λ →+* Λ}

theorem existsBlowupTowerOnTorusFrames (hFN : FiniteNormalization Λ) : TorusFrameHypotheses.ExistsBlowupTowerOnTorusFrames Λ p κ red sb tb φb := by
  intro K _ _ _ j F O _ _ _ Vp hOP
  have hD := hOP.1
  have hDM := dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red sb tb φb hFN hD K j F hOP.2.2.1
  exact existsBlowupTower_of_chartAxioms_of_dimAddPDegreeDescends F _ _ _ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD) (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD)
    (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hD hFN) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN) hDM

theorem principalAtTowerTopOnTorusFrames (hFN : FiniteNormalization Λ) (hOf : SeminormPointLiftsToUntiltPoint Λ tb κ p) (hZ : ExistsZariskiChartAt Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hT : RadiusIdealNormLtOne Λ tb) : TorusFrameHypotheses.PrincipalAtTowerTopOnTorusFrames Λ p κ red sb tb φb := by
  intro K _ _ _ j F O _ _ _ Vp hOP
  have hD := hOP.1
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN
  have hPt := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hD
  have hMemOwnClosedRadiusBall := memOwnClosedRadiusBall_of_existsChartLiftAtCenter hD F hOP.2.1 hOP.2.2.1 (existsChartLiftAtCenter_of_chartPointExtendsAlongChartMap hZ hX Vp F) (fun _ => True)
  exact towerTopIdealSinglyGenerated F _ _ hV (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) hM hPt hOf (BlowupFoundationsOfFrobeniusLift.principalOfNormPowEqMonomial Λ hD hFN)
    (radiusHypothesisPersists_of_chartAxioms F _ _ (BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hD) hV (BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hD hFN) hM (dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red sb tb φb hFN hD K j F hOP.2.2.1))
    (schwarzBoundForTowerLevel_of_normConstOnUnitBall F _ _ hMemOwnClosedRadiusBall (existsTubePointSameAdmissibleNormsOnBlowup_of_properties tb F _ _ hV hPt hM (BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hD hFN)) (normConstOnUnitBallOfPrincipal_of_normalizedBlowupIsVariety F _ _ (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hD hFN))
      (schwarzLemmaOnRadiusBall_of_radiusIdealNormLtOne tb hM hT F _)) hMemOwnClosedRadiusBall hOP.2.1 hOP.2.2.1

theorem constancyPreservedOnTorusFrames (hFN : FiniteNormalization Λ) (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red sb tb φb) (hZ : ExistsZariskiChartAt Λ) (hX : ChartPointExtendsAlongChartMap.{u})
    (hRS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ)
    (hBallProperties : ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (O : Type u) [CommRing O]
      [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), StandardUntiltHypotheses Λ p κ red sb tb φb F Vp →
        InUnitBallOfConstNormOnBall Vp tb F ∧ ExistsLogLiftChartPair Vp tb F) :
    TorusFrameHypotheses.ConstancyPreservedOnTorusFrames Λ p κ red sb tb φb := by
  intro K _ _ _ j F O _ _ _ Vp hOP
  have hD := hOP.1
  have hFp := hOP.2.1
  have hsc := hOP.2.2.1
  have hSL := existsChartLiftAtCenter_of_chartPointExtendsAlongChartMap (κ := κ) (red := red) (s := sb) (t := tb) (φ := φb) hZ hX Vp F
  have hBL := hBallProperties K j F O Vp hOP
  exact constancyPreservedByTowerLevel_of_ballComparison F _ _ (ballComparisonForStableModel_of_inUnitBallOfConstNormOnBall F _ _ hBL.1 hBL.2 hRS)
    (existsTubePointSameCoherentNormsInUnitBall_of_properties tb Vp F _ (BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hD) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hD hFN)) (closedRadiusBallSubsetUnitBall_of_frobeniusLiftBase hD hCM F _)
    (unitBallTrans_of_normalizedBlowupIsVariety Vp tb F _ (BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hD hFN)) (unitBallEqChartBallOne_of_existsChartLiftAtCenter hD hX F hFp hsc hCM hSL)
    (memOwnClosedRadiusBall_of_existsChartLiftAtCenter hD F hFp hsc hSL _) hBL.1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
