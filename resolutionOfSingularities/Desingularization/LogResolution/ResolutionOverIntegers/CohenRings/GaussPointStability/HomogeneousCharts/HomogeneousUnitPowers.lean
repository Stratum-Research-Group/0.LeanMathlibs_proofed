import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.CoordinateIdealSet
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpan
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem homogeneousUnit_zpow_mul_mem_span (q : ℤ) {l : ℤ} {x : K''} (hx : x ∈ Submodule.span (weightZeroPart (K' := K') E) (monomialGeneratorsOfWeight H l)) :
    H.ν ^ q * x ∈ Submodule.span (weightZeroPart (K' := K') E) (monomialGeneratorsOfWeight H (l + q * H.w)) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, ha, hw, rfl⟩ := h
    refine Submodule.subset_span ⟨a + unitExponent H q, ⟨fun i => ?_, fun j => ?_⟩, ?_, ?_⟩
    · simpa [unitExponent] using ha.1 i
    · simpa [unitExponent] using ha.2 j
    · rw [map_add, hw, exponentWeight_unitExponent]
    · rw [character_add, character_unitExponent, mul_comm]
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : H.ν ^ q * (a • x) = a • (H.ν ^ q * x) := by
      show H.ν ^ q * ((a : K'') * x) = (a : K'') * (H.ν ^ q * x)
      ring
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem prod_mem_weightZeroPart_not_mem_coordinateIdealSet (t : ℕ → K'') (ht0 : ∀ j, t j ∈ weightZeroPart (K' := K') E) (htm : ∀ j, t j ∉ coordinateIdealSet H) (s : Finset ℕ) :
    (∏ j ∈ s, t j) ∈ weightZeroPart (K' := K') E ∧ (∏ j ∈ s, t j) ∉ coordinateIdealSet H := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨(weightZeroPart (K' := K') E).one_mem, one_not_mem_coordinateIdealSet H⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact ⟨Subalgebra.mul_mem _ (ht0 j) ih.1, mul_not_mem_coordinateIdealSet H (ht0 j) ih.1 (htm j) ih.2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
