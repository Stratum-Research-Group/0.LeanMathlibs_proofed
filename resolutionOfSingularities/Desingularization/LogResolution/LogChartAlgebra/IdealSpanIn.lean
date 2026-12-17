import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LocalPrincipalization.NormalizedBlowupOfVariety
namespace Desingularization.LogResolution.BirationalAlgebra.IdealSpans
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Desingularization.LogResolution.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_span_eq_spanIn (R : Subalgebra k K) (X : Set K) : (span R X : Set K) = Desingularization.LogRegularModels.spanIn R X := rfl

end Desingularization.LogResolution.BirationalAlgebra.IdealSpans
