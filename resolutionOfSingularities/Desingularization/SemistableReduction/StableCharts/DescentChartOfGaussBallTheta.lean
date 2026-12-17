import Desingularization.SemistableReduction.StableCharts.DescentChartOfLaterExtension
import Desingularization.SemistableReduction.StableCharts.StabilityOfConjugation
import Desingularization.SemistableReduction.PushedTowers.GenericityOfSolutions
import Desingularization.SemistableReduction.EquivariantFamilies.InverseMapsToGaussBall
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords Desingularization.SemistableReduction.LocalMonomialization
namespace DescentChart

theorem existsDescentChartOfLaterExtension_of_thetaMapsGaussBall
    (hB : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → TowerExtensions.Specialization.GenericBallPoints.ThetaMapsIntoGaussBall (X := X) (Y := Y))
    (hB' : UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (N : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (n : ℕ) (FF : Fin n → IsometricFamily K a) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (X : ChartTowerData p K a FF ℓA) (Y : PushedValuation X),
      Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation _) K) → IsGaussTuple (normValuation _) K.val a 1 → TowerExtensions.Specialization.GenericBallPoints.ThetaMapsOntoGaussBall (X := X) (Y := Y)) : ExistsDescentChartOfLaterExtension.{u} := by
  refine TowerExtensions.DescentChart.existsDescentChartOfLaterExtension_of_thetaInv ?_ hB hB' ?_
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y _ _
    obtain ⟨hBg, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    exact EquivariantActions.thetaInvMapsToBall_of_henselianValuesMemHenselization (henselianValuesMemHenselization_of_isAlgClosed (TowerExtensions.ChartSubring.normValuation_algebraMap_eq_one hBg))
  · intro k κ _ _ _ _ _ p _ _ hinf K N a n FF nA ℓA X Y _ _
    obtain ⟨hBg, hcomp⟩ := largeAndComplete.{u} k κ p hinf
    haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
    haveI := hcomp
    have hw := TowerExtensions.ChartSubring.normValuation_algebraMap_eq_one hBg
    exact StableToricRefinement.stability_of_genericSolution (existsProductChart hw) (NormValuationDescent.chartHenselizationClosed_normValuation hw)
      (StableToricRefinement.varsMemHenselization_of_baseParamGenericAtId (NormValuationDescent.chartHenselizationClosed_normValuation hw) StableToricRefinement.baseParamGenericAtId) (pointsExtendToHenselization hw) (henselianValuesMemHenselization_of_isAlgClosed hw)
      StableToricRefinement.ConjugationFamilies.AdditiveSystems.genericityOfSolutions

end DescentChart
end Desingularization.SemistableReduction.FormalFlows
