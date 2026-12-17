import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryExponent
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 n⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
