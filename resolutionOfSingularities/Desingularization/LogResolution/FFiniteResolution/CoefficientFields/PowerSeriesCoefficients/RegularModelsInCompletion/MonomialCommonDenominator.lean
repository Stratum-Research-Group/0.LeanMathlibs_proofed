import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.ApproximatingSubalgebra
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCommonDenominator

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1)
  {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)

include hw hx0 in
theorem isMonomialInCompletion_pow {m : Ω} (hm : IsMonomialInCompletion w R x m) (k : ℕ) : IsMonomialInCompletion w R x (m ^ k) := by
  induction k with
  | zero => simpa using isMonomialInCompletion_one w R x
  | succ k ih => rw [pow_succ]; exact isMonomialInCompletion_mul w R hw x hx0 ih hm

include hw hx0 in
theorem exists_isMonomialInCompletion_common_denominator {κ : Subfield Ω} {K : IntermediateField κ Ω} (A₀ A A' : Subalgebra κ K) (m j : K)
    (hm : m ∈ A₀) (hmm : IsMonomialInCompletion w R x (m : Ω)) (hA : ∀ f ∈ A, ∃ k : ℕ, ∃ a ∈ A₀, f = a / m ^ k)
    (hj : j ∈ A) (hj0 : j ≠ 0) (hjm : IsMonomialInCompletion w R x (j : Ω)) (hA' : ∀ f ∈ A', ∃ s : ℕ, j ^ s * f ∈ A) :
    ∃ b : K, b ∈ A₀ ∧ b ≠ 0 ∧ IsMonomialInCompletion w R x (b : Ω) ∧ ∀ f ∈ A', ∃ n : ℕ, ∃ a ∈ A₀, f = a / b ^ n := by
  have hm0 : m ≠ 0 := by
    intro h; apply ne_zero_of_isMonomialInCompletion w R x hx0 hmm; rw [h]; rfl
  obtain ⟨k, aj, haj, hjk⟩ := hA j hj
  have haj' : aj = j * m ^ k := by rw [hjk, div_mul_cancel₀ _ (pow_ne_zero _ hm0)]
  have hb0 : m * aj ≠ 0 := by
    rw [haj']; exact mul_ne_zero hm0 (mul_ne_zero hj0 (pow_ne_zero _ hm0))
  refine ⟨m * aj, A₀.mul_mem hm haj, hb0, ?_, ?_⟩
  · have : ((m * aj : K) : Ω) = (m : Ω) * ((j : Ω) * (m : Ω) ^ k) := by rw [haj']; push_cast; rfl
    rw [this]
    exact isMonomialInCompletion_mul w R hw x hx0 hmm (isMonomialInCompletion_mul w R hw x hx0 hjm (isMonomialInCompletion_pow w R hw x hx0 hmm k))
  · intro f hf
    obtain ⟨s, hs⟩ := hA' f hf
    obtain ⟨t, a, ha, hjf⟩ := hA _ hs
    have ha' : a = j ^ s * f * m ^ t := by rw [← div_mul_cancel₀ a (pow_ne_zero t hm0), ← hjf]
    refine ⟨s + t, a * m ^ (k * s) * m ^ s * aj ^ t,
      A₀.mul_mem (A₀.mul_mem (A₀.mul_mem ha (A₀.pow_mem hm _)) (A₀.pow_mem hm _)) (A₀.pow_mem haj _), ?_⟩
    rw [eq_div_iff (pow_ne_zero _ hb0), ha', haj']
    ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialCommonDenominator
