import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RegularQuotientKernel
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial Pointwise
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem mem_nonUnitsIn_iff_mem_maximalIdeal {R : Subalgebra Λ K} [IsLocalRing R] (x : R) :
    (x : K) ∈ nonUnitsIn R ↔ x ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff]
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

theorem mul_nonUnitsIn_eq_image_maximalIdeal_mul (R : Subalgebra Λ K) [IsLocalRing R] :
    {z : K | ∃ x ∈ nonUnitsIn R, ∃ y ∈ nonUnitsIn R, z = x * y} =
      ((↑) : R → K) '' ((IsLocalRing.maximalIdeal R : Set R) * (IsLocalRing.maximalIdeal R : Set R)) := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨x, hx.1⟩ * ⟨y, hy.1⟩,
      Set.mul_mem_mul ((mem_nonUnitsIn_iff_mem_maximalIdeal ⟨x, hx.1⟩).1 hx) ((mem_nonUnitsIn_iff_mem_maximalIdeal ⟨y, hy.1⟩).1 hy), rfl⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, (mem_nonUnitsIn_iff_mem_maximalIdeal x).2 hx, y, (mem_nonUnitsIn_iff_mem_maximalIdeal y).2 hy, rfl⟩

theorem mem_spanIn_mul_nonUnitsIn_iff_mem_maximalIdeal_sq (R : Subalgebra Λ K) [IsLocalRing R] (x : R) :
    (x : K) ∈ spanIn R {z : K | ∃ x ∈ nonUnitsIn R, ∃ y ∈ nonUnitsIn R, z = x * y} ↔ x ∈ IsLocalRing.maximalIdeal R ^ 2 := by
  rw [mul_nonUnitsIn_eq_image_maximalIdeal_mul, coe_mem_spanIn_image_iff, ← Ideal.span_mul_span', Ideal.span_eq, pow_two]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare
