import Desingularization.SemistableReduction.StableCharts.DescentChart
import Desingularization.SemistableReduction.StableCharts.DynamicsExistence
import Desingularization.SemistableReduction.StableCharts.SpecializationAndChart
import Desingularization.SemistableReduction.StableCharts.SpecializationChartOfPushDown
import Desingularization.SemistableReduction.StableCharts.UnitBallOfGenericShift
import Desingularization.SemistableReduction.StableCharts.BallPointLevelsOnSecondChart
import Desingularization.SemistableReduction.StableCharts.ThirdChartElements
import Desingularization.SemistableReduction.StableCharts.StableToricRefinementOfBallNormTransfer
import Desingularization.SemistableReduction.StableCharts.BallNormTransferCongruence
import Desingularization.SemistableReduction.StableCharts.StableToricRefinementOfStabilityCriteria
import Desingularization.SemistableReduction.StableCharts.NormValuationCase
import Desingularization.SemistableReduction.StableCharts.HenselianValuesInHenselization
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.StabilityCriteria
import Desingularization.SemistableReduction.StableCharts.ToricRefinementPointExtension
import Desingularization.SemistableReduction.EquivariantFamilies.Specialization
import Desingularization.SemistableReduction.EquivariantFamilies.NormPreservingSpecialization
import Desingularization.SemistableReduction.StableCharts.GenericShiftOfCommutingTheta
import Desingularization.SemistableReduction.StableCharts.BallPointExtension
import Desingularization.SemistableReduction.EquivariantFamilies.ProductChartOfMonomials
import Desingularization.SemistableReduction.EquivariantFamilies.BoundaryPreimage
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace DescentChart

theorem existsDescentChartOfLaterExtension_of_genericShift
    (hMapsBallInto : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.GenericShiftMapsInto (X := X) (Y := Y))
    (hUnderStanding : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.GenericShiftMapsOnto (X := X) (Y := Y))
    (hBform : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.BallNormTransferFamilies (X := X) (Y := Y))
    (hC2 : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsProductChartOfMonomials (X := X) (Y := Y)) : ExistsDescentChartOfLaterExtension.{u} := by
  refine UnitBallLifting.exists_descentChart_of_dynamics ?_ ?_ ?_ hC2 ?_ ?_ ?_ ?_ ?_
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y _ _
    exact ChartPushDown.existsDynamics
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y hv ha
    obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    have hw := ChartSubring.normValuation_algebraMap_eq_one hB
    exact Specialization.existsSpecializationAndChart_of_existsSpecializationChart (henselianValuesMemHenselization_of_isAlgClosed hw)
      (Specialization.existsSpecializationChart_of_existsChartPushDown ha (NormValuationDescent.chartHenselizationClosed_normValuation hw) existsSpecialization existsSpecializationPreservingNorms ChartPushDown.existsChartPushDown
        (Specialization.GenericBallPoints.unitBallEqLocalHenselization_of_genericShift (Specialization.GenericBallPoints.ballPointsInLevelSix_of_thetaOnSecondChart (Specialization.RationalRankCharts.ProductChartMemLocalHenselization.thetaChart_generically_of_towerExtensionInverse towerExtensionInverse hv ha))
          (hMapsBallInto k κ p hinf K N a n FF nA ℓA X Y hv ha) (hUnderStanding k κ p hinf K N a n FF nA ℓA X Y hv ha)))
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y hv ha
    obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    have hw := ChartSubring.normValuation_algebraMap_eq_one hB
    exact StableToricRefinement.existsStableToricRefinement_of_ballBound_families_tori (NormValuationDescent.existsStableToricRefinementOfBallBound_normValuation hw (pointsExtendToHenselization hw)) (hBform k κ p hinf K N a n FF nA ℓA X Y hv ha)
      (StableToricRefinement.ballNormTransferTori_of_baseParamGenericAtId StableToricRefinement.baseParamGenericAtId)
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y _ _ Z
    exact StableToricRefinement.baseParamGenericAtId Z
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact pointsExtendToHenselization (ChartSubring.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact pointsExtendToToricRefinement_of_perfectBaseField (ChartSubring.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact stabilityCriteriaHold_of_valuation_algebraMap_eq_one (ChartSubring.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact existsProductChart (ChartSubring.normValuation_algebraMap_eq_one hB)

theorem existsDescentChartOfLaterExtension_of_thetaCommutes
    (hA : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.ThetaCommutesWithPoint (X := X) (Y := Y))
    (hAi : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.ThetaInvMapsToBall (X := X) (Y := Y))
    (hB : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.ThetaMapsIntoGaussBall (X := X) (Y := Y))
    (hB' : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.ThetaMapsOntoGaussBall (X := X) (Y := Y))
    (hBform : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.BallNormTransferFamilies (X := X) (Y := Y))
    (hC2 : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → ExistsProductChartOfMonomials (X := X) (Y := Y)) : ExistsDescentChartOfLaterExtension.{u} := by
  refine existsDescentChartOfLaterExtension_of_genericShift ?_ ?_ hBform hC2
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y hv ha
    exact Specialization.GenericBallPoints.genericShiftMapsInto_of_thetaCommutesWithPoint Specialization.GenericBallPoints.BallPointLevels.ballPointExtendsWithNorms
      (Specialization.GenericBallPoints.BallPointLevels.thetaOfBallPointExtends_of_thetaOnSecondChart (Specialization.RationalRankCharts.ProductChartMemLocalHenselization.thetaChart_generically_of_towerExtensionInverse towerExtensionInverse hv ha))
      (hA k κ p hinf K N a n FF nA ℓA X Y hv ha) (hB k κ p hinf K N a n FF nA ℓA X Y hv ha)
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y hv ha
    exact Specialization.GenericBallPoints.genericShiftMapsOnto_of_thetaCommutesWithPoint Specialization.GenericBallPoints.BallPointLevels.ballPointExtendsWithNorms
      (Specialization.GenericBallPoints.BallPointLevels.thetaOfBallPointExtends_of_thetaOnSecondChart (Specialization.RationalRankCharts.ProductChartMemLocalHenselization.thetaChart_generically_of_towerExtensionInverse towerExtensionInverse hv ha))
      (hA k κ p hinf K N a n FF nA ℓA X Y hv ha) (hAi k κ p hinf K N a n FF nA ℓA X Y hv ha)
      (hB' k κ p hinf K N a n FF nA ℓA X Y hv ha)

theorem existsDescentChartOfLaterExtension_of_thetaInv
    (hAi : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.ThetaInvMapsToBall (X := X) (Y := Y))
    (hB : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.ThetaMapsIntoGaussBall (X := X) (Y := Y))
    (hB' : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → Specialization.GenericBallPoints.ThetaMapsOntoGaussBall (X := X) (Y := Y))
    (hBform : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.BallNormTransferFamilies (X := X) (Y := Y)) : ExistsDescentChartOfLaterExtension.{u} := by
  refine existsDescentChartOfLaterExtension_of_thetaCommutes ?_ hAi hB hB' hBform ?_
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y hv ha
    obtain ⟨hBg, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact EquivariantActions.thetaCommutesWithPoint_of_henselianValuesMemHenselization (henselianValuesMemHenselization_of_isAlgClosed (ChartSubring.normValuation_algebraMap_eq_one hBg))
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y _ _
    exact EquivariantActions.existsProductChartOfMonomials

end DescentChart
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
