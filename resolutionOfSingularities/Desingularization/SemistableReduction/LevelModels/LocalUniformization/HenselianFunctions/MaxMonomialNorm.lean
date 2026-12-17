import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricRefinementStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
open scoped NNReal
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.UnitBallMonomials

theorem valuation_eq_one_of_isUnit {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) (a : w.valuationSubring)
    (ha : IsUnit a) : w (a : Ω) = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h1 : w (a : Ω) * w (b : Ω) = 1 := by
    rw [← map_mul]
    have : ((a * b : w.valuationSubring) : Ω) = 1 := by rw [hb]; rfl
    have e : (a : Ω) * (b : Ω) = 1 := this
    rw [e, map_one]
  have ha1 : w (a : Ω) ≤ 1 := (w.mem_valuationSubring_iff _).1 a.2
  have hb1 : w (b : Ω) ≤ 1 := (w.mem_valuationSubring_iff _).1 b.2
  refine le_antisymm ha1 ?_
  by_contra hlt
  push Not at hlt
  have : w (a : Ω) * w (b : Ω) < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hb1) hlt
  exact this.ne h1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.UnitBallMonomials
