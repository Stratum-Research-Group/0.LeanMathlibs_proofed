import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallWitnessSeries
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace BallWitnessData
variable (D : BallWitnessData A C z)

theorem differenceCoeff_eq_sum (e : ℕ) : (D.differenceCoeff e : Ω) = ∑ i ∈ Finset.range e, (D.normalizedWitnessCoeff (i + 1) : Ω) * D.normalizedDenominatorCoeff (e - (i + 1)) := by
  have h : (D.differenceCoeff e : Ω) = D.normalizedProductCoeffValue e - D.normalizedWitnessCoeff 0 * D.normalizedDenominatorCoeff e := rfl
  rw [h, normalizedProductCoeffValue_eq, convolution_eq_sum_range, Finset.sum_range_succ', Nat.sub_zero]; ring

theorem norm_differenceCoeff_find_eq_one (hE : ∃ E, 0 < E ∧ ‖(D.normalizedWitnessCoeff E : Ω)‖ = 1) : ‖(D.differenceCoeff (Nat.find hE) : Ω)‖ = 1 := by
  classical
  have hspec := Nat.find_spec hE
  have hmin : ∀ m < Nat.find hE, ¬ (0 < m ∧ ‖(D.normalizedWitnessCoeff m : Ω)‖ = 1) := fun m hm => Nat.find_min hE hm
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hE = m + 1 := ⟨Nat.find hE - 1, by omega⟩
  rw [D.differenceCoeff_eq_sum, hm, Finset.sum_range_succ, Nat.sub_self, D.normalizedDenominatorCoeff_zero, Subalgebra.coe_one, mul_one]
  have hu1 : ‖(D.normalizedWitnessCoeff (m + 1) : Ω)‖ = 1 := by rw [← hm]; exact hspec.2
  have hrest : ‖∑ i ∈ Finset.range m, (D.normalizedWitnessCoeff (i + 1) : Ω) * D.normalizedDenominatorCoeff (m + 1 - (i + 1))‖ < 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (⟨0, by simp [h0]⟩ : (Finset.range m).Nonempty) (fun i => (D.normalizedWitnessCoeff (i + 1) : Ω) * D.normalizedDenominatorCoeff (m + 1 - (i + 1)))
    refine lt_of_le_of_lt hle ?_
    rw [Finset.mem_range] at hi
    have hlt : ‖(D.normalizedWitnessCoeff (i + 1) : Ω)‖ < 1 := by
      have h1 : ‖(D.normalizedWitnessCoeff (i + 1) : Ω)‖ ≤ 1 := norm_le_one_of_mem_ring C (D.normalizedWitnessCoeff (i + 1)).2
      have h2 : ‖(D.normalizedWitnessCoeff (i + 1) : Ω)‖ ≠ 1 := fun h => hmin (i + 1) (by omega) ⟨Nat.succ_pos i, h⟩
      exact lt_of_le_of_ne h1 h2
    rw [norm_mul]
    calc ‖(D.normalizedWitnessCoeff (i + 1) : Ω)‖ * ‖(D.normalizedDenominatorCoeff (m + 1 - (i + 1)) : Ω)‖ ≤ ‖(D.normalizedWitnessCoeff (i + 1) : Ω)‖ * 1 := by
          gcongr; exact norm_le_one_of_mem_ring C (D.normalizedDenominatorCoeff _).2
      _ < 1 := by rw [mul_one]; exact hlt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu1]; exact ne_of_lt hrest), hu1]
  exact max_eq_right hrest.le

noncomputable def truncatedPolynomial (N : ℕ) : Polynomial Ω := ∑ e ∈ Finset.range (N + 1), Polynomial.C (D.differenceCoeff e : Ω) * X ^ e

theorem truncatedPolynomial_coeff (N i : ℕ) : (D.truncatedPolynomial N).coeff i = if i < N + 1 then (D.differenceCoeff i : Ω) else 0 := by
  unfold truncatedPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem truncatedPolynomial_eval (N : ℕ) (c : Ω) : (D.truncatedPolynomial N).eval c = ∑ e ∈ Finset.range (N + 1), (D.differenceCoeff e : Ω) * c ^ e := by
  unfold truncatedPolynomial
  rw [eval_finsetSum]
  simp

end BallWitnessData
end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
