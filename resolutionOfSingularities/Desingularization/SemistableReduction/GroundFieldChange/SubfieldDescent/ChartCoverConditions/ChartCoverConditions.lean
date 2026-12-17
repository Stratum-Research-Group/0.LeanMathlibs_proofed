import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.RegularSemistableLocalRings.SemistableChartCover
import Desingularization.SemistableReduction.GroundFieldChange.SubfieldDescent.SemistableChartCover

open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

theorem chartCover_of_three_conditions (hH : HasGenericFiberLogCoordinatesOverForm.{u}) (hS : ChartSpecDescends.{u}) (hL : CommutativeAlgebraAtLevels.{u}) : ExistsFiniteCoverBySemistableOrHorizontalCharts.{u} :=
  fun kk _ _ _ g _ rft K _ _ L A hF hch hlev hver hhor =>
    exists_finite_cover_isSemistableLogChartAt_or_isGenericFiberChartAt hH hS g K L
      (LogChartAxioms.logChartNearGoodPoint L.valuation ((propertiesAtAllLevels_of_normalizationIsFG hL kk g rft).openE L.toDiscreteSubfieldOver) ((propertiesAtAllLevels_of_normalizationIsFG hL kk g rft).inf L.toDiscreteSubfieldOver))
      A hF hch hlev hver hhor

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
