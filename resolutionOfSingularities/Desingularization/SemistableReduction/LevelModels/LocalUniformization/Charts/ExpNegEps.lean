import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ExpNegEpsProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace JacobianValuationBounds
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem expNegEps_eq_sInf (C : ValuationChart w K) : C.expNegEps =
    sInf {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsRefinedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J} := rfl

theorem expNegEps_le_of_isLogJacobian {C C' : ValuationChart w K} {J : Ω} (h : C.IsRefinedBy C') (hJ : C.IsLogJacobian C' J) :
    C.expNegEps ≤ w J :=
  csInf_le (OrderBot.bddBelow _) ⟨C', J, h, hJ, rfl⟩

theorem valuation_pos_of_isMonomial {C : ValuationChart w K} {f : Ω} (h : C.IsMonomial f) : 0 < w f := by
  rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
  exact h.ne_zero

end JacobianValuationBounds

open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.JacobianValuationBounds in
theorem expNegEpsBoundedMonotoneTendsToOne_of_logJacobian {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.LogJacobianMonomialMultiplicative k Ω w) (hJ' : LogJacobianExistsAndMultiplicative k Ω w) (hO : LocalUniformizationOneRingDirected k Ω w) : ExpNegEpsBoundedMonotoneTendsToOne k Ω w := by
  intro K hK C
  have pos : IsFull w K → 0 < C.expNegEps := by
    rintro ⟨C₀, h₀⟩
    obtain ⟨D, hCD, hC₀D⟩ := (hO K).2 hK C C₀
    obtain ⟨J₀, -, -, -, e₀⟩ := hJ K hK C₀ D hC₀D
    obtain ⟨J, -, hm, -, e⟩ := hJ K hK C D hCD
    have hD : 0 < D.expNegEps := by
      rw [e₀] at h₀
      exact pos_iff_ne_zero.2 fun h => by rw [h, mul_zero] at h₀; exact lt_irrefl 0 h₀
    rw [e]
    exact mul_pos (valuation_pos_of_isMonomial hm) hD
  refine ⟨?_, ?_, pos, ?_⟩
  · obtain ⟨J, hl, -, hm, -⟩ := hJ K hK C C (ValuationChart.IsRefinedBy.refl C)
    exact (expNegEps_le_of_isLogJacobian (ValuationChart.IsRefinedBy.refl C) hl).trans (C.valuation_le_one hm)
  · intro C' hCC'
    obtain ⟨J, -, -, hm, e⟩ := hJ K hK C C' hCC'
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (C'.valuation_le_one hm)
  · intro hF θ hθ
    have h0 := pos hF
    rcases eq_zero_or_pos θ with rfl | hθ0
    · exact ⟨C, ValuationChart.IsRefinedBy.refl C, h0⟩
    have hlt : C.expNegEps < C.expNegEps / θ := by
      rw [lt_div_iff₀ hθ0]
      exact mul_lt_of_lt_one_right h0 hθ
    have hne : {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsRefinedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J}.Nonempty := by
      obtain ⟨J, hl, -⟩ := hJ K hK C C (ValuationChart.IsRefinedBy.refl C)
      exact ⟨_, C, J, ValuationChart.IsRefinedBy.refl C, hl, rfl⟩
    rw [expNegEps_eq_sInf] at hlt
    obtain ⟨_, ⟨C', J', hCC', hl', rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    rw [← expNegEps_eq_sInf] at hlt'
    obtain ⟨J, hl, hm, -, e⟩ := hJ K hK C C' hCC'
    have hw : w J' = w J := by
      rcases ((hJ' K C C' hCC').2 J hl).2.2.1 J' hl' with h | h
      · rw [h]
      · rw [h, Valuation.map_neg]
    rw [hw, lt_div_iff₀ hθ0, e] at hlt'
    exact ⟨C', hCC', lt_of_mul_lt_mul_left hlt' (by positivity)⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
