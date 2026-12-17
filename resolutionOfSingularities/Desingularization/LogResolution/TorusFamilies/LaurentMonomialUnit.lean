import Desingularization.LogResolution.TorusFamilies.SpanIn
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
open MvPowerSeries
namespace Desingularization.LogResolution.Torification.SpanInIdeals
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def laurentMonomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

theorem laurentMonomial_eq_coe_laurentMonomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a = (laurentMonomialUnit e a : K) := rfl

end Desingularization.LogResolution.Torification.SpanInIdeals
