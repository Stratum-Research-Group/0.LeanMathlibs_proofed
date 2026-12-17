import Desingularization.SemistableReduction.StableCharts.ShiftedPointInHahnField
import Desingularization.SemistableReduction.StableCharts.PushedValuation
import Desingularization.SemistableReduction.StableCharts.IsometricOnAdjoin
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness

open Desingularization.SemistableReduction.LocalMonomialization

theorem elUpFieldRangeOfHyp : ELUpFieldRangeOfHyp.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 →
      normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := by
    intro c hc
    ext
    simpa using hBig.triv c hc
  exact ProductChartPushforward.hasLocalMonomialization_fieldRange (pointsExtendToHenselization hw) (existsProductChart hw) Y H (ProductChartPushforward.isIsometricOnAdjoin_of_standingHypotheses Y H)

end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
