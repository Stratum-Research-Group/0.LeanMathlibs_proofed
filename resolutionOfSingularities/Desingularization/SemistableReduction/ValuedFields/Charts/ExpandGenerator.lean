import Desingularization.SemistableReduction.ValuedFields.Charts.ExpandDenominators
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace SeparableDescent
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem expand_apply_generator {K' : IntermediateField k Ω} (C' : MonomialChart w K') (f : Polynomial Ω) (τ c' : Ω)
    (n : ℕ) (hn : f.natDegree = n + 1) (hfc' : f.eval c' = 0) (hu0 : (derivative f).eval c' ≠ 0)
    (hsmall : ∀ i, 2 ≤ i → C'.IsContainedInFull ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') ∧
      w ((τ - c') ^ (i - 1) * (hasseDeriv i f).eval c' / (derivative f).eval c') < 1) :
    ∃ σ : ℕ → Ω, (∀ i, C'.IsContainedInFull (σ i) ∧ w (σ i) < 1) ∧ ∀ i, (τ - c') ^ i * (hasseDeriv i f).eval τ =
      (τ - c') * (derivative f).eval c' * (((Nat.choose 1 i : ℕ) : Ω) + σ i) := by
  set d := τ - c'
  set a : ℕ → Ω := fun j => d ^ (j - 1) * (hasseDeriv j f).eval c' / (derivative f).eval c' with ha
  refine ⟨fun i => ∑ j ∈ Finset.range n, (((j + 2).choose i : ℕ) : Ω) * a (j + 2), fun i => ⟨?_, ?_⟩, fun i => ?_⟩
  · exact MonomialChart.IsContainedInFull.sum _ fun j _ => MonomialChart.IsContainedInFull.mul_left (C'.R.natCast_mem _) (hsmall (j + 2) (by omega)).1
  · refine w.map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_natCast_le_one _)) (hsmall (j + 2) (by omega)).2
  · have hτ : τ = d + c' := by simp [d]
    rw [hτ, hasseDeriv_expand, hn, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, hasseDeriv_zero', hasseDeriv_one', hfc', pow_zero, pow_one, mul_zero, zero_mul,
      add_zero]
    rw [mul_add, Finset.mul_sum, add_comm (_ * _ * _)]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ha]
      rw [show j + 2 - 1 = j + 1 by omega]
      field_simp
      ring
    · ring

end SeparableDescent
end Desingularization.SemistableReduction.RegularModels.ValuationCharts
