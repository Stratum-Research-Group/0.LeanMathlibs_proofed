import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ToricRefinement.AdaptedMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ToricRefinement.DenseGroundValues
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {K : IntermediateField k Ω}

def IsBoundedMonomial (C : ValuationChart w K) (ψ : Ω) (s : ℝ≥0) : Prop :=
  ∃ γ : k, γ ≠ 0 ∧ ∃ e ∈ C.R, w e = 1 ∧ ∃ a : Fin C.r → ℤ,
    ψ = algebraMap k Ω γ * e * ∏ i, C.x i ^ a i ∧ (w ψ < 1 → w ψ < s ^ shiftedMonomialDegree a)

theorem exists_isBoundedMonomial_of_isMonomial (C : ValuationChart w K) {ψ : Ω} (h : C.IsMonomial ψ) : ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s → IsBoundedMonomial C ψ s := by
  obtain ⟨γ, hγ, e, he, he1, a, hψ⟩ := h
  by_cases hlt : w ψ < 1
  · obtain ⟨t, ht1, ht⟩ := exists_lt_one_lt_pow hlt (shiftedMonomialDegree a)
    refine ⟨t, ht1, fun s hts => ⟨γ, hγ, e, he, he1, a, hψ, fun _ => ?_⟩⟩
    exact ht.trans_le (pow_le_pow_left₀ zero_le hts _)
  · exact ⟨0, zero_lt_one, fun s _ => ⟨γ, hγ, e, he, he1, a, hψ, fun h => absurd h hlt⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement
