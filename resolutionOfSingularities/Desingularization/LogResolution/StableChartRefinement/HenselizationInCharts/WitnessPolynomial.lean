import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.NormalizedWitnessSummability
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : PowerSeriesFlow L} {C : ValuationChart (normValuation Ω) L} {z : C.R}
namespace NormalizedBetaWitness
variable (D : NormalizedBetaWitness A C z)

theorem witnessPolyCoeff_eq_sum (e : ℕ) : (D.witnessPolyCoeff e : Ω) = ∑ i ∈ Finset.range e, (D.witnessCoeffDivNormalizer (i + 1) : Ω) * D.normalizedDenominatorCoeff (e - (i + 1)) := by
  have h : (D.witnessPolyCoeff e : Ω) = D.normalizedNumeratorCoeff e - D.witnessCoeffDivNormalizer 0 * D.normalizedDenominatorCoeff e := rfl
  rw [h, normalizedNumeratorCoeff_eq_convolution, convolution_eq, Finset.sum_range_succ', Nat.sub_zero]; ring

theorem norm_witnessPolyCoeff_find_eq_one (hE : ∃ E, 0 < E ∧ ‖(D.witnessCoeffDivNormalizer E : Ω)‖ = 1) : ‖(D.witnessPolyCoeff (Nat.find hE) : Ω)‖ = 1 := by
  classical
  have hspec := Nat.find_spec hE
  have hmin : ∀ m < Nat.find hE, ¬ (0 < m ∧ ‖(D.witnessCoeffDivNormalizer m : Ω)‖ = 1) := fun m hm => Nat.find_min hE hm
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hE = m + 1 := ⟨Nat.find hE - 1, by omega⟩
  rw [D.witnessPolyCoeff_eq_sum, hm, Finset.sum_range_succ, Nat.sub_self, D.normalizedDenominatorCoeff_zero, Subalgebra.coe_one, mul_one]
  have hu1 : ‖(D.witnessCoeffDivNormalizer (m + 1) : Ω)‖ = 1 := by rw [← hm]; exact hspec.2
  have hrest : ‖∑ i ∈ Finset.range m, (D.witnessCoeffDivNormalizer (i + 1) : Ω) * D.normalizedDenominatorCoeff (m + 1 - (i + 1))‖ < 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (⟨0, by simp [h0]⟩ : (Finset.range m).Nonempty) (fun i => (D.witnessCoeffDivNormalizer (i + 1) : Ω) * D.normalizedDenominatorCoeff (m + 1 - (i + 1)))
    refine lt_of_le_of_lt hle ?_
    rw [Finset.mem_range] at hi
    have hlt : ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ < 1 := by
      have h1 : ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ ≤ 1 := norm_le_one_of_mem_centerRing C (D.witnessCoeffDivNormalizer (i + 1)).2
      have h2 : ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ ≠ 1 := fun h => hmin (i + 1) (by omega) ⟨Nat.succ_pos i, h⟩
      exact lt_of_le_of_ne h1 h2
    rw [norm_mul]
    calc ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ * ‖(D.normalizedDenominatorCoeff (m + 1 - (i + 1)) : Ω)‖ ≤ ‖(D.witnessCoeffDivNormalizer (i + 1) : Ω)‖ * 1 := by
          gcongr; exact norm_le_one_of_mem_centerRing C (D.normalizedDenominatorCoeff _).2
      _ < 1 := by rw [mul_one]; exact hlt
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu1]; exact ne_of_lt hrest), hu1]
  exact max_eq_right hrest.le

noncomputable def truncatedPoly (N : ℕ) : Polynomial Ω := ∑ e ∈ Finset.range (N + 1), Polynomial.C (D.witnessPolyCoeff e : Ω) * X ^ e

theorem truncatedPoly_coeff (N i : ℕ) : (D.truncatedPoly N).coeff i = if i < N + 1 then (D.witnessPolyCoeff i : Ω) else 0 := by
  unfold truncatedPoly
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem truncatedPoly_eval (N : ℕ) (c : Ω) : (D.truncatedPoly N).eval c = ∑ e ∈ Finset.range (N + 1), (D.witnessPolyCoeff e : Ω) * c ^ e := by
  unfold truncatedPoly
  rw [eval_finsetSum]
  simp

end NormalizedBetaWitness
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
