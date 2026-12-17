import Desingularization.LogResolution.LocalPrincipalization.StandingHypotheses
namespace Desingularization.LogResolution.Patching.ResolutionConditions
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_of_mem_span_of_subset {S : Subalgebra k K} {A : Set K} (hA : A ⊆ S) : ∀ f ∈ span S A, f ∈ S := by
  intro f hf
  induction hf using span_induction with
  | mem x hx => exact hA hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem r.2 a

theorem le_localizationAt (A : Subalgebra k K) (p) : A ≤ Desingularization.LogRegularModels.localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

end Desingularization.LogResolution.Patching.ResolutionConditions
