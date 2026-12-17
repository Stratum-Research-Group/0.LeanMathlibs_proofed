import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAvoidingOne
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']

theorem weightZeroPart_mono {T : K''} {E E' : Subalgebra k K''} (h : E ≤ E') : weightZeroPart (K' := K') E ≤ weightZeroPart (K' := K') E' := by
  intro x hx
  have hx' := (mem_weightZeroPart_iff (T := T)).1 hx
  exact (mem_weightZeroPart_iff (T := T)).2 ⟨h hx'.1, hx'.2⟩

theorem mem_span_of_le {R0 R1 : Subalgebra k K''} (h : R0 ≤ R1) {S : Set K''} {x : K''}
    (hx : x ∈ Submodule.span R0 S) : x ∈ Submodule.span R1 S := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span h
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (⟨a, h a.2⟩ : R1) • x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem mul_mem_span {R1 : Subalgebra k K''} {S : Set K''} {a x : K''} (ha : a ∈ R1)
    (hx : x ∈ Submodule.span R1 S) : a * x ∈ Submodule.span R1 S := by
  have hm := Submodule.smul_mem _ (⟨a, ha⟩ : R1) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at hm

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
