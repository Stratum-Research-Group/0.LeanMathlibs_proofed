import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement

namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

theorem regularOfStrictNormalCrossings_of_sncIffRegularParameters (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (h : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffRegularParameters k) : RegularOfStrictNormalCrossings k := by
  intro K _ _ W π hW R hR hs
  have := RegularParameters.isLocalRing_of_mem hW hR
  exact ((h K π R (RegularParameters.isPoint_of_mem hW hR)).1 hs).1
end Desingularization.SemistableReduction.SchemeModels

