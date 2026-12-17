import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRingsNormal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.DualDerivations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartAscentHenselRoot
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationInvariance
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem chartRingsNormal (hg : IsGround k Ω w) : ChartRingsNormal k Ω w :=
  chartRingsNormal_of_chartHasStandardPresentation (isAdmissibleBase hg) (chartHasStandardPresentation hg)

theorem dualDerivationsExist (hg : IsGround k Ω w) : DualDerivationsExist k Ω w :=
  dualDerivationsExist_of_chartHasStandardPresentation (isAdmissibleBase hg) (chartHasStandardPresentation hg)

theorem chartExtendsAlongHenselRoot (hg : IsGround k Ω w) : ChartExtendsAlongHenselRoot k Ω w :=
  chartExtendsAlongHenselRoot_of_chartRingsNormal chartExtendsSameResidue (chartRingsNormal hg)

theorem ascendsAlongHenselRootAdjoin_of_isGround (hg : IsGround k Ω w) : AscendsAlongHenselRootAdjoin k Ω w :=
  ascendsAlongHenselRootAdjoin_of_chartExtendsAlongHenselRoot (chartExtendsAlongHenselRoot hg) (localUniformizationOneRingDirected hg)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
