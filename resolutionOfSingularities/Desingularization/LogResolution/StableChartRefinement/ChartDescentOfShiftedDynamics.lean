import Desingularization.LogResolution.StableChartRefinement.ChartDescent
import Desingularization.LogResolution.StableChartRefinement.BallNormPreservation
import Desingularization.LogResolution.PushedValuations.SolutionsPreserveGeneric
import Desingularization.LogResolution.HahnFieldEmbeddings.InverseDynamicsIntoBall
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.LocalMonomialization
namespace ChartDescent

theorem hasChartDescent_of_shiftedDynamics
    (hB : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsMapsInto (X := X) (Y := Y))
    (hB' : StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → AutomorphismFamily κg K a) (nA : ℕ) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X),
      IsValuedFunctionFieldOverGround κg K → IsGaussTuple (normValuation _) K.val a 1 → ChartDynamics.Specialization.BallPoints.ShiftedDynamicsSurjects (X := X) (Y := Y)) : HasChartDescent.{u} := by
  refine ChartDynamics.ChartDescentCriteria.hasChartDescent_of_inverseDynamics_of_shiftedDynamics ?_ hB hB' ?_
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _
    obtain ⟨hBg, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact AdditiveWords.inverseDynamicsMapsIntoBall_of_henselianFunctionValues (henselianFunctionValuesMemHenselization (ChartDynamics.ChartCompatibility.normValuation_algebraMap_eq_one hBg))
  · intro k κ _ _ _ _ _ p _ _ hinf κg K N a n FF nA ℓA X Y _ _
    obtain ⟨hBg, hcomp⟩ := hahnFieldIsLargeComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    have hw := ChartDynamics.ChartCompatibility.normValuation_algebraMap_eq_one hBg
    have hL := HahnFieldRefinements.chartHenselizationClosed hw
    exact StableToricRefinement.preservesBallNormsFamilies (existsProductChart hw) hL
      (StableToricRefinement.varsMemHenselization_of_isGenericAtIdentity hL StableToricRefinement.isGenericAtIdentity) (pointsExtendToHenselization hw) (henselianFunctionValuesMemHenselization hw)
      StableToricRefinement.FamilyEquivariance.AdditiveSystems.solutionsPreserveGeneric

end ChartDescent
end Desingularization.LogResolution.PushedBall
