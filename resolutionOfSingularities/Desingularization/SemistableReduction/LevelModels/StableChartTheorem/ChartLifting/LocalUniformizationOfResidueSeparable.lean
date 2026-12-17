import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.ChartLiftToAmbient
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.CenterGeneratedByCoordinates
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.ChartRingLocalization
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.ChartDimensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.AffineRingDescent
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

theorem embeddedLocalUniformizationOfResolution_of_residueSeparable
    (hS : ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0), ChartResidueSeparable k Ω w) :
    EmbeddedLocalUniformizationOfResolution.{u} :=
  embeddedLocalUniformizationOfResolution_of_chartLiftsToAmbient (fun k Ω _ _ _ w => affineRingDescendsToIntermediateField k Ω w)
    (fun k Ω _ _ _ w => chartLiftsToAmbient_of_centerGenerated_residueSeparable (chartCenterGeneratedByCoordinates k Ω w) (hS k Ω w) (chartRingIsLocalizationOfFG k Ω w) (chartDimensionsEqInvariants k Ω w))

end Desingularization.SemistableReduction.LevelSubrings
