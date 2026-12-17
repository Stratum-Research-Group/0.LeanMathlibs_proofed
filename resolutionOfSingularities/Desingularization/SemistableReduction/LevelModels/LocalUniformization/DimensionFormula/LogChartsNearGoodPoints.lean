import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem logChartNearGoodPoint_of_chartEtaleOverLogCoordinates (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hD : DimensionFormulaFiniteType (k := k))
    (hE : LogChartsNearGoodPoints.ChartEtaleOverLogCoordinates vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : LogChartNearGoodPoint vk := by
  have hI := LogChartsNearGoodPoints.chartLogCoordinatesIndependent_of_dimensionFormula k hB hD
  exact LogChartsNearGoodPoints.logChartNearGoodPoint_of_etale_of_independent vk hB hI hE hM1

theorem logChartNearGoodPoint_of_perfectBaseField (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hV : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties vk)
    (hD : DimensionFormulaFiniteType (k := k)) (hU : EtaleOfFormallyUnramifiedInjective vk) (hN : MonoidTermAlgebraIsIntegrallyClosed vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : LogChartNearGoodPoint vk := by
  have hE := LogChartsNearGoodPoints.chartEtaleOverLogCoordinates_of_isIntegrallyClosed k hB hU hN hM1
  exact logChartNearGoodPoint_of_chartEtaleOverLogCoordinates k hB hD hE hM1

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
