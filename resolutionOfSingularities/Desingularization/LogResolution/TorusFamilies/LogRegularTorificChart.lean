import Desingularization.LogResolution.TorusFamilies.TorificChartMonoid
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem isUnitIn_of_dominates {R₃ R'' : Subalgebra k K'} (hd : Desingularization.LogRegularModels.Dominates R'' R₃) {u : K'} (hu : u ∈ R₃)
    (hu' : Desingularization.LogRegularModels.IsUnitIn R'' u) : Desingularization.LogRegularModels.IsUnitIn R₃ u := by
  by_contra hn
  exact (hd.2 ⟨hu, hn⟩).2 hu'

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood
