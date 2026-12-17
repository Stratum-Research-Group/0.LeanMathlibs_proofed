import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ChartExtensionProperties
namespace Desingularization.SemistableReduction.CubeTranslations

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem existsCenter_of_valuationPoint (hP : SeminormPointProperties k) : ExistsCenterOfBoundedSubalgebra k := by
  intro K _ _ w A hR _ h1
  refine hP.cen_ex ?_ h1
  rw [hR]
  exact le_top

end Desingularization.SemistableReduction.CubeTranslations
