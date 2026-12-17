import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightFiltration
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedChartDecomposition
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {T : K''} {E : Subalgebra k K''}

theorem mem_and_hasWeight_of_mem_span {S : Set K''} (ht : Transcendental K' T) {l : ℤ} (hS : ∀ g ∈ S, g ∈ E ∧ HasWeight (K' := K') T l g)
    {x : K''} (hx : x ∈ Submodule.span (weightZeroPart (K' := K') E) S) : x ∈ E ∧ HasWeight (K' := K') T l x := by
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental ht
  induction hx using Submodule.span_induction with
  | mem x h => exact hS x h
  | zero => exact ⟨E.zero_mem, hasWeight_zero l⟩
  | add x y _ _ hx hy => exact ⟨E.add_mem hx.1 hy.1, hasWeight_add hx.2 hy.2⟩
  | smul a x _ hx =>
    rw [smul_eq_coe_mul]
    have ha := (mem_weightZeroPart_iff (T := T)).1 a.2
    exact ⟨E.mul_mem ha.1 hx.1, hasWeight_congr (zero_add l) (hasWeight_mul hT ha.2 hx.2)⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
