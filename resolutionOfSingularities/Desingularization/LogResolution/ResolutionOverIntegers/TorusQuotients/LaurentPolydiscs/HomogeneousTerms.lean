import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PowerSeriesExpansion
import Mathlib.RingTheory.Valuation.LocalSubring
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

namespace LaurentPresentation

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K') [IsLocalRing O] :
    ∃ W : Subalgebra k K', (∀ z : K', z ∈ W ∨ z⁻¹ ∈ W) ∧ Dominates W O := by
  let L : LocalSubring K' := @LocalSubring.mk K' _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K', z ∈ O → z ∈ B := fun z hz => hle hz
  let W : Subalgebra k K' := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨W, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K') = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

end LaurentPresentation
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
