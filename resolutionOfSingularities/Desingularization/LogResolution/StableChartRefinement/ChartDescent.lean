import Desingularization.LogResolution.StableChartRefinement.ChartDescentOfToricPoints
import Desingularization.LogResolution.StableChartRefinement.PushDownChart
import Desingularization.LogResolution.StableChartRefinement.SpecializationWithCharts
import Desingularization.LogResolution.StableChartRefinement.SpecializationChartOfDynamicsBall
import Desingularization.LogResolution.StableChartRefinement.DynamicsBallOfBallPointLevels
import Desingularization.LogResolution.StableChartRefinement.BallPointLevelsOfSpecialization
import Desingularization.LogResolution.StableChartRefinement.ThirdChartSpecialization
import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfBallNorms
import Desingularization.LogResolution.StableChartRefinement.BallNormsOfTori
import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfProductChart
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
import Desingularization.LogResolution.StableChartRefinement.GaussTuplePermutation
import Desingularization.LogResolution.StableChartRefinement.LaurentMonomialNorm
import Desingularization.LogResolution.HahnFieldEmbeddings.SpecializationExistence
import Desingularization.LogResolution.HahnFieldEmbeddings.GenericSpecializationNorms
import Desingularization.LogResolution.StableChartRefinement.MapsBallOfHenselianCommutation
import Desingularization.LogResolution.StableChartRefinement.BallPointExtension
import Desingularization.LogResolution.HahnFieldEmbeddings.RefinedSecondChart
import Desingularization.LogResolution.HahnFieldEmbeddings.BoundaryParameterPreimages
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace ChartDescentCriteria

theorem hasChartDescent_of_mapsBall_of_existsRefinedSecondChart
    (hMapsBallInto : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.MapsBallInto (X := X) (Y := Y))
    (hUnderStanding : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.MapsBallOnto (X := X) (Y := Y))
    (hBform : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.PreservesBallNormsFamilies (X := X) (Y := Y))
    (hC2 : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ExistsRefinedSecondChart (X := X) (Y := Y)) : HasChartDescent.{u} := by
  refine UnitBallMoves.hasChartDescent_of_henselianAndToricPoints ?_ ?_ ?_ hC2 ?_ ?_ ?_ ?_ ?_
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _
    exact GenericDynamics.dynamicsExists
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    have hw := ChartCompatibility.normValuation_algebraMap_eq_one hB
    exact Specialization.specialisationWithChartsExists_of_henselianFunctionValues (henselianFunctionValuesMemHenselization hw)
      (Specialization.specialisationChartExists_of_dynamicsBallEqUnitBall ha (HahnFieldRefinements.chartHenselizationClosed hw) specialisationExists genericSpecialisationPreservesNorms GenericDynamics.pushDownChartExists
        (Specialization.BallPoints.dynamicsBallEqUnitBall_of_ballPointsInLevel (Specialization.BallPoints.ballPointsInLevel_of_eventuallySpecializationProperties (Specialization.PushedChart.PushedChartHenselizationContains.eventuallySpecializationProperties thetaInverseExtensionComp hv ha))
          (hMapsBallInto k κ p hinf κg K N a n FF nA ℓA X Y hv ha) (hUnderStanding k κ p hinf κg K N a n FF nA ℓA X Y hv ha)))
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact StableToricRefinement.stableToricRefinementExists_of_preservesBallNorms (HahnFieldRefinements.existsStableRefinementOfFull_of_isLargeHahnField hB) (hBform k κ p hinf κg K N a n FF nA ℓA X Y hv ha)
      (StableToricRefinement.preservesBallNormsTori_of_isGenericAtIdentity StableToricRefinement.isGenericAtIdentity)
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _ Z
    exact StableToricRefinement.isGenericAtIdentity Z
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact pointsExtendToHenselization (ChartCompatibility.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact pointsExtendToToricRefinement (ChartCompatibility.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact stabilityProperties (ChartCompatibility.normValuation_algebraMap_eq_one hB)
  · intro k κ _ _ _ _ _ p _ _ hinf
    obtain ⟨hB, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact existsProductChart (ChartCompatibility.normValuation_algebraMap_eq_one hB)

theorem hasChartDescent_of_henselianCommutesWithPoint
    (hA : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.HenselianCommutesWithPoint (X := X) (Y := Y))
    (hAi : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.InverseDynamicsMapsIntoBall (X := X) (Y := Y))
    (hB : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y))
    (hB' : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y))
    (hBform : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.PreservesBallNormsFamilies (X := X) (Y := Y))
    (hC2 : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ExistsRefinedSecondChart (X := X) (Y := Y)) : HasChartDescent.{u} := by
  refine hasChartDescent_of_mapsBall_of_existsRefinedSecondChart ?_ ?_ hBform hC2
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    exact Specialization.BallPoints.mapsBallInto_of_henselianCommutesWithPoint Specialization.BallPoints.SecondChartExtension.ballPointsExtend
      (Specialization.BallPoints.SecondChartExtension.thetaBallPointsExtend_of_eventuallySpecializationProperties (Specialization.PushedChart.PushedChartHenselizationContains.eventuallySpecializationProperties thetaInverseExtensionComp hv ha))
      (hA k κ p hinf κg K N a n FF nA ℓA X Y hv ha) (hB k κ p hinf κg K N a n FF nA ℓA X Y hv ha)
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    exact Specialization.BallPoints.mapsBallOnto_of_henselianCommutesWithPoint Specialization.BallPoints.SecondChartExtension.ballPointsExtend
      (Specialization.BallPoints.SecondChartExtension.thetaBallPointsExtend_of_eventuallySpecializationProperties (Specialization.PushedChart.PushedChartHenselizationContains.eventuallySpecializationProperties thetaInverseExtensionComp hv ha))
      (hA k κ p hinf κg K N a n FF nA ℓA X Y hv ha) (hAi k κ p hinf κg K N a n FF nA ℓA X Y hv ha)
      (hB' k κ p hinf κg K N a n FF nA ℓA X Y hv ha)

theorem hasChartDescent_of_inverseDynamics_of_shiftedDynamics
    (hAi : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.InverseDynamicsMapsIntoBall (X := X) (Y := Y))
    (hB : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y))
    (hB' : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y))
    (hBform : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → StableToricRefinement.PreservesBallNormsFamilies (X := X) (Y := Y)) : HasChartDescent.{u} := by
  refine hasChartDescent_of_henselianCommutesWithPoint ?_ hAi hB hB' hBform ?_
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y hv ha
    obtain ⟨hBg, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact AdditiveWords.henselianCommutesWithPoint_of_henselianFunctionValues (henselianFunctionValuesMemHenselization (ChartCompatibility.normValuation_algebraMap_eq_one hBg))
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _
    exact AdditiveWords.existsRefinedSecondChart

end ChartDescentCriteria
end ChartDynamics
end Desingularization.LogResolution.PushedBall
