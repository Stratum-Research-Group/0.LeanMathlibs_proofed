import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FrobeniusImageOrthogonal

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

open Classical in
noncomputable def trivialValuation (Ω : Type u) [Field Ω] : Valuation Ω ℝ≥0 := 1

theorem trivialValuation_eq_one_of_ne_zero {x : Ω} (h : x ≠ 0) : trivialValuation Ω x = 1 := by
  classical exact Valuation.one_apply_of_ne_zero h

theorem trivialValuation_le_one (x : Ω) : trivialValuation Ω x ≤ 1 := by
  classical exact Valuation.one_apply_le_one x

theorem IsOrthogonal.trivialValuation {S : Subfield Ω} {ι : Type*} [Fintype ι] {a : ι → Ω} (ha : IsOrthogonal w S a) :
    IsOrthogonal (Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions.trivialValuation Ω) S a := by
  refine ⟨ha.1, fun c hc i => ?_⟩
  by_cases h : c i * a i = 0
  · rw [h, map_zero]; exact zero_le
  · have h2 : ∑ j, c j * a j ≠ 0 := fun h0 => by
      have := ha.2 c hc i
      rw [h0, map_zero] at this
      exact h ((Valuation.zero_iff w).1 (le_antisymm this zero_le))
    rw [trivialValuation_eq_one_of_ne_zero h2]; exact trivialValuation_le_one _

end Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions
