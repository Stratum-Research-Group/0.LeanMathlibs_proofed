import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.DecompositionOfOne
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedMaximalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.OpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightSubmodules
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.NonzeroWeight
section
open DirectSum
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''}
  [GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.sub_one_not_mem_of_mem_weight_ne_zero {mm : Ideal E} (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.IsGradedMaximal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) mm) {w : ℤ} (hw : w ≠ 0) {ν : E}
    (hν : ν ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) w)
    (hνm : ν ∉ mm) : ν - 1 ∉ mm := by
  intro h
  have h0 := hm.hom w h
  rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
    decompose_of_mem_same (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) hν,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.decompose_one_of_ne_zero (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.weightSubmodule (K' := K') T E) hw, sub_zero] at h0
  exact hνm h0

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.NonzeroWeight
