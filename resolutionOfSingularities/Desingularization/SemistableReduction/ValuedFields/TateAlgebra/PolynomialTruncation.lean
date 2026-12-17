import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IdempotentDecomposition
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

lemma exists_polynomial_lift {E : Type u} [Field E] (K' : Subfield E) {σ : Type} (P : MvPolynomial σ E)
    (h : ∀ I, P.coeff I ∈ K') : ∃ q : MvPolynomial σ K', MvPolynomial.map K'.subtype q = P := by
  have hmem : P ∈ Set.range (MvPolynomial.map K'.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact hmem

lemma exists_truncation {σ : Type} {F : Type u} [NormedField F] {f : MvPowerSeries σ F} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : MvPolynomial σ F, ∀ K, ‖coeff K f - coeff K (Q : MvPowerSeries σ F)‖ ≤ ε := by
  classical
  refine ⟨∑ K ∈ (hf ε hε).toFinset, MvPolynomial.monomial K (coeff K f), fun K => ?_⟩
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · simp [hε.le]
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at h
    rw [sub_zero]
    exact h.le

lemma real_inequality {S K0 T ε : ℝ} {p : ℕ} (hp : 2 ≤ p) (hS0 : 0 ≤ S) (hK0 : 0 ≤ K0) (hT : 0 ≤ T)
    (hε : ε = 1 / (2 * (T + 1) ^ 2 * (K0 + 1))) (hSle : S ≤ T * ε) (hSLeMulPow : S ≤ K0 * S ^ p) :
    S = 0 := by
  by_contra hne
  have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hne)
  have hden : 0 < 2 * (T + 1) ^ 2 * (K0 + 1) := by positivity
  have hTε : T * ε ≤ 1 / 2 := by
    rw [hε, mul_one_div, div_le_iff₀ hden]
    nlinarith [sq_nonneg T]
  have hS1 : S ≤ 1 := by linarith
  have hpow : S ^ p ≤ S ^ 2 := pow_le_pow_of_le_one hS0 hS1 hp
  have h2 : S ≤ K0 * S ^ 2 := hSLeMulPow.trans (mul_le_mul_of_nonneg_left hpow hK0)
  have h3 : 1 ≤ K0 * S := by
    have hh : S * 1 ≤ S * (K0 * S) := by nlinarith
    exact le_of_mul_le_mul_left hh hSpos
  have h4 : K0 * S ≤ K0 * (T * ε) := mul_le_mul_of_nonneg_left hSle hK0
  have h5 : K0 * (T * ε) < 1 := by
    rw [hε, mul_one_div, mul_div_assoc', div_lt_one hden]
    nlinarith [sq_nonneg T, mul_nonneg hK0 hT]
  linarith

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation
