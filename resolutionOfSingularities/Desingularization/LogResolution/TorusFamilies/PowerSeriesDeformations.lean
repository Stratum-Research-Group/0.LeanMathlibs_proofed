import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.PresentationChains.BallPresentationsTorification
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.Torification
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}
abbrev SeriesAlgHom (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Type) := K →ₐ[k] MvPowerSeries σ K
def PreservesCoeffSet (τ : K → MvPowerSeries σ K) (S : Set K) : Prop := ∀ f ∈ S, CoeffsIn S (τ f)
end
end Desingularization.LogResolution.Torification
