import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayUnitsMonotone
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem isUnitIn_pow {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a)
    (n : ℕ) : IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero _ ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
