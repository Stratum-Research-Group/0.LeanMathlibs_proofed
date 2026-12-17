import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.InteriorShift
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {l : ℕ}

theorem sum_union_ite_mem_left {M : Type u} [AddCommMonoid M] (D E : Finset (Fin l → ℤ)) (F : (Fin l → ℤ) → M) :
    ∑ d ∈ D ∪ E, (if d ∈ D then F d else 0) = ∑ d ∈ D, F d := by
  rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]

theorem sum_union_ite_mem_right {M : Type u} [AddCommMonoid M] (D E : Finset (Fin l → ℤ)) (F : (Fin l → ℤ) → M) :
    ∑ d ∈ D ∪ E, (if d ∈ E then F d else 0) = ∑ d ∈ E, F d := by
  rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
