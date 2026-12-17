import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion Set
open scoped Pointwise
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hb : IsUnitIn R (unitMonomial C.e (boundaryExponent C)))
    {t : K} (ht : t ∈ boundaryMonoid π R) : IsUnitIn R t := by
  obtain ⟨a, ha, u, hu, rfl⟩ := C.mono t ht.1 ht.2.1 ht.2.2
  have hea : IsUnitIn R (unitMonomial C.e a) := by
    obtain ⟨N, hN⟩ := exists_pow_boundaryExponent_mem_spanIn C ha
    obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.1 hN
    refine ⟨unitMonomial_mem_of_mem_monoid C ha, unitMonomial_ne_zero a, ?_⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hre
      exact pow_ne_zero N (unitMonomial_ne_zero (boundaryExponent C)) hre
    have h1 : (unitMonomial C.e a)⁻¹ = r * ((unitMonomial C.e (boundaryExponent C)) ^ N)⁻¹ := by
      rw [hre, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
    rw [h1]
    exact R.mul_mem hr (isUnitIn_pow hb N).2.2
  refine ⟨R.mul_mem hu.1 hea.1, mul_ne_zero hu.2.1 hea.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem hu.2.2 hea.2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
