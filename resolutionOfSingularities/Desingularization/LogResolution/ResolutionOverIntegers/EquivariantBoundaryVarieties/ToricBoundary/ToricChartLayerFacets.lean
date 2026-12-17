import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem coe_mem_spanIn_of_mem_ideal_span {R : Subalgebra k K} {S : Set K} {x : R} (hx : x ∈ Ideal.span {y : R | (y : K) ∈ S}) :
    (x : K) ∈ spanIn R S := by
  unfold spanIn
  rw [SetLike.mem_coe]
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [Subalgebra.coe_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact Submodule.smul_mem _ c ha

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
