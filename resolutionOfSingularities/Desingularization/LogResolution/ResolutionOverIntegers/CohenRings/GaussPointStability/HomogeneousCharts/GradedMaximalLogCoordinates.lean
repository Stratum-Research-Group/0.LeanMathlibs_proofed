import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.OpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''} [GradedRing (weightSubmodule (K' := K') T E)]

theorem sub_one_not_mem_of_mem_weight_ne_zero {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm) {w : ℤ} (hw : w ≠ 0) {ν : E}
    (hν : ν ∈ (weightSubmodule (K' := K') T E) w)
    (hνm : ν ∉ mm) : ν - 1 ∉ mm := by
  intro h
  have hh := hm.hom w h
  rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
    decompose_of_mem_same (weightSubmodule (K' := K') T E) hν,
    decompose_one_of_ne_zero (weightSubmodule (K' := K') T E) hw, sub_zero] at hh
  exact hνm hh

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousLogCoordinates
