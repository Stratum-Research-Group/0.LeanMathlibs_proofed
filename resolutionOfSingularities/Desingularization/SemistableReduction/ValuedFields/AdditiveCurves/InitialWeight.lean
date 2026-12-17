import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrthogonalPowers
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ImmediateOrthogonality

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

open Classical in
noncomputable def initialWeight (Ω : Type u) [Field Ω] : Valuation Ω ℝ≥0 := 1

theorem weight_of_ne {x : Ω} (h : x ≠ 0) : initialWeight Ω x = 1 := by
  classical exact Valuation.one_apply_of_ne_zero h

theorem weight_le_one (x : Ω) : initialWeight Ω x ≤ 1 := by
  classical exact Valuation.one_apply_le_one x

theorem Orthogonal.of_trivial {S : Subfield Ω} {ι : Type*} [Fintype ι] {a : ι → Ω} (ha : Orthogonal w S a) :
    Orthogonal (initialWeight Ω) S a := by
  refine ⟨ha.1, fun c hc i => ?_⟩
  by_cases h : c i * a i = 0
  · rw [h, map_zero]; exact zero_le
  · have h2 : ∑ j, c j * a j ≠ 0 := fun h0 => by
      have := ha.2 c hc i
      rw [h0, map_zero] at this
      exact h ((Valuation.zero_iff w).1 (le_antisymm this zero_le))
    rw [weight_of_ne h2]; exact weight_le_one _

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ImmediateOrthogonality
