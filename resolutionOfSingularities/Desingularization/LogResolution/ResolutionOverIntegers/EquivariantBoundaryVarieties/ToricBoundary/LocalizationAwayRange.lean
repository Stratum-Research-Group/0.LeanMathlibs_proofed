import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartOfLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mul_mem_nonUnitsIn {R : Subalgebra k K} {a b : K} (ha : a ∈ nonUnitsIn R) (hb : b ∈ R) : a * b ∈ nonUnitsIn R := by
  refine ⟨R.mul_mem ha.1 hb, fun h => ha.2 ?_⟩
  have h0 : b ≠ 0 := right_ne_zero_of_mul h.2.1
  refine ⟨ha.1, left_ne_zero_of_mul h.2.1, ?_⟩
  have : a⁻¹ = b * (a * b)⁻¹ := by field_simp [left_ne_zero_of_mul h.2.1]
  rw [this]; exact R.mul_mem hb h.2.2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
