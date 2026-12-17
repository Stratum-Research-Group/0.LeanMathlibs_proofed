import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LocalPrincipalization.NormalizedBlowupOfVariety
namespace Desingularization.LogResolution.BirationalAlgebra.NormalizedBlowup
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Desingularization.LogResolution.BirationalAlgebra Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem idealPow_eq_span_pow (I : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) :
    idealPow I n R = ((span R (I R) ^ n : Submodule R K) : Set K) := rfl

end Desingularization.LogResolution.BirationalAlgebra.NormalizedBlowup
