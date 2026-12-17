import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.CoordinateMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAvoidingOne
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAvoidingOneSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightFiltration
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomialsSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpanSupplement
open scoped BigOperators
section
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates p T E r f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.homogeneousUnit_zpow_mul_mem_span (q : ℤ) {l : ℤ} {x : K''} (hx : x ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomialGeneratorsOfWeight H l)) :
    H.ν ^ q * x ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomialGeneratorsOfWeight H (l + q * H.w)) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, hw, rfl⟩ := h
    refine Submodule.subset_span ⟨a + _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.singleNu H q, ⟨fun i => ?_, fun j => ?_⟩, ?_, ?_⟩
    · simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.singleNu] using ha.1 i
    · simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.singleNu] using ha.2 j
    · rw [map_add, hw, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weight_singleNu]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_singleNu, mul_comm]
  | zero =>
    rw [mul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.smul_eq_coe_mul, mul_left_comm, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.smul_eq_coe_mul]
    exact Submodule.smul_mem _ _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.prod_mem_weightZeroPart_and_not_mem (t : ℕ → K'') (ht0 : ∀ j, t j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E) (htm : ∀ j, t j ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H) (s : Finset ℕ) :
    (∏ j ∈ s, t j) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E ∧ (∏ j ∈ s, t j) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E).one_mem, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.one_not_mem H⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact ⟨Subalgebra.mul_mem _ (ht0 j) ih.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mul_not_mem H (ht0 j) ih.1 (htm j) ih.2⟩

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpanSupplement
