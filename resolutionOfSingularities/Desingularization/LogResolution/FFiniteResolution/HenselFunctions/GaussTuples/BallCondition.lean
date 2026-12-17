import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.FormalFlowConditions
import Desingularization.LogResolution.StableChartRefinement.CloseMovesAndJacobianBound
import Desingularization.LogResolution.HahnFieldEmbeddings.ShiftedDynamicsInto
import Desingularization.LogResolution.HahnFieldEmbeddings.ArrowTargetInverseDomain
import Desingularization.LogResolution.HahnFieldEmbeddings.AdmissibleLocalSubalgebra
import Desingularization.LogResolution.HahnFieldEmbeddings.BoundaryParameterPreimages
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselizationPresentation
import Desingularization.LogResolution.HahnFieldEmbeddings.RingHomOfPresentedFunctions
import Desingularization.LogResolution.LiftedPoints.ShiftedDynamicsSurjective
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords

theorem standingHypotheses_ballCondition_of_isGaussTuple : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
      (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ)
      (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y) := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ ha
  obtain ⟨hBg, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI := hcomp
  exact PulledPointFunction.shiftedDynamicsMapsInto_of_henselianCommutesWithPoint ha memHenselizationIsPresented existsRingHomOfPresentedFunctions AdmissibleLocalSubalgebra.existsAdmissibleLocalSubalgebra
    (AdditiveWords.henselianCommutesWithPoint_of_henselianFunctionValues (henselianFunctionValuesMemHenselization (ChartDynamics.ChartCompatibility.normValuation_algebraMap_eq_one hBg)))

theorem standingHypotheses_ballConditionConverse_of_isGaussTuple : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
      (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ)
      (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y) := by
  intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ ha
  obtain ⟨hBg, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  haveI := hcomp
  exact ShiftedDynamicsSurjectivity.shiftedDynamicsSurjects_of_henselianCommutesWithPoint memHenselizationIsPresented existsRingHomOfPresentedFunctions
    (PulledPointFunction.arrowTargetMemInverseDomain_of_existsAdmissibleLocalSubalgebra memHenselizationIsPresented existsRingHomOfPresentedFunctions AdmissibleLocalSubalgebra.existsAdmissibleLocalSubalgebra)
    (AdditiveWords.henselianCommutesWithPoint_of_henselianFunctionValues (henselianFunctionValuesMemHenselization (ChartDynamics.ChartCompatibility.normValuation_algebraMap_eq_one hBg))) ha

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
