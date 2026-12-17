import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CentersInNormalizedBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem subset_idealIntegralClosure (R : Subalgebra k K) (I : Set K) : I ⊆ idealIntegralClosure R I := fun f hf =>
  ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => by
    by_cases h : i = 1
    · subst h; simpa using subset_span hf
    · simp [h], by simp⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
