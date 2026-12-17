import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_one_eq (R : Subalgebra k K) : spanIn R {1} = R :=
  Set.Subset.antisymm (spanIn_subset_self (Set.singleton_subset_iff.mpr R.one_mem))
    (subset_spanIn_of_isUnitIn_mem (Submodule.subset_span rfl) (NormalAffineChart.isUnitIn_one R))

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
