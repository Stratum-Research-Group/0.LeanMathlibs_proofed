import Desingularization.SemistableReduction.StableCharts.ThetaPushInHahnField
import Desingularization.SemistableReduction.StableCharts.ThetaPushAdditivity
import Desingularization.SemistableReduction.StableCharts.GaussShiftContractionOfNearness
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization

theorem thetaPushAdditiveInHahnField : ThetaPushAdditiveInHahnField.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hC := underStandingHypotheses_closeImpliesUniformlyNear elUpFieldRangeOfHyp k κ p hrk K₀ j T N n nA a FF ℓA X Y H
  have hS := gaussShiftContraction_of_closeImpliesUniformlyNear hBig Y H.preserves_center_lowers_corank H.moves_points_over_valuation H.ga hC
  have hN := thetaPushNearShiftedPoint_of_closeImpliesUniformlyNear hBig Y H.preserves_center_lowers_corank H.ga hC
  exact thetaPushAdditive_of_gaussShiftContraction hBig Y H.preserves_center_lowers_corank H.moves_points_over_valuation H.ga hN hS

end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
