import Desingularization.LogResolution.TorusFamilies.KernelCharacter
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.TorificQuotientUnramified
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification
universe u

theorem radical_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  unfold Desingularization.LogRegularModels.radical Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

end Desingularization.LogResolution.Torification.TorificQuotientUnramified
