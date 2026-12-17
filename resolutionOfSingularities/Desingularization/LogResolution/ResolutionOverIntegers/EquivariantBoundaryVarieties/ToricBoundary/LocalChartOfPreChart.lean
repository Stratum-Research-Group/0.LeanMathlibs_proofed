import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationAwayRange
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem eq_zero_of_mem_of_neg_mem {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (ha' : -a ∈ C.Q) : a = 0 := by
  have e1 : unitMonomial C.e a * unitMonomial C.e (-a) = 1 := by
    rw [← unitMonomial_add, add_neg_cancel]
    simp [unitMonomial]
  have hinv : (unitMonomial C.e a)⁻¹ = unitMonomial C.e (-a) := inv_eq_of_mul_eq_one_right e1
  have hu : IsUnitIn R (unitMonomial C.e a) := by
    refine ⟨C.mem a ha, unitMonomial_ne_zero _ _, ?_⟩
    rw [hinv]
    exact C.mem _ ha'
  refine C.inj a ha 0 C.Q.zero_mem (unitMonomial C.e a) hu ?_
  show unitMonomial C.e a = unitMonomial C.e a * unitMonomial C.e 0
  simp [unitMonomial]

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
