import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyMonomialNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace Domination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

lemma spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact subset_spanIn S hy
  | zero => exact (Submodule.span R' S).zero_mem
  | add y z _ _ hy hz => exact (Submodule.span R' S).add_mem hy hz
  | smul a y _ hy =>
    have h2 := (Submodule.span R' S).smul_mem (⟨a, h a.2⟩ : R') hy
    rw [Subalgebra.smul_def, smul_eq_mul] at h2 ⊢
    exact h2

end Domination
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
