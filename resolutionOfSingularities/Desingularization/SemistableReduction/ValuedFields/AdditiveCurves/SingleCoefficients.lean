import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DifferenceFunction
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P]

lemma coeff_single_X_mul (a b : Fin j) (y : GlobalFrames.series j P) :
    coeff (Finsupp.single b 1) ((X a : GlobalFrames.series j P) * y) = if b = a then constantCoeff y else 0 := by
  rw [show (X a : GlobalFrames.series j P) = X a ^ 1 by rw [pow_one], X_pow_eq, coeff_monomial_mul, one_mul]
  by_cases h : b = a
  · subst h; rw [if_pos le_rfl, if_pos rfl, tsub_self, coeff_zero_eq_constantCoeff_apply]
  · rw [if_neg h, if_neg]
    intro hle
    have := hle a
    simp [Finsupp.single_apply, Ne.symm h] at this

lemma coeff_single_X_two_mul (a b : Fin j) (y : GlobalFrames.series j P) :
    coeff (Finsupp.single b 1) ((X a : GlobalFrames.series j P) ^ 2 * y) = 0 := by
  rw [X_pow_eq, coeff_monomial_mul, if_neg]
  intro hle
  have := hle a
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at this
  split_ifs at this <;> omega

lemma descFactorial_pred (n : ℕ) (hn : 1 ≤ n) : n.descFactorial (n - 1) = n.factorial := by
  have := Nat.descFactorial_succ n (n - 1)
  rw [show n - 1 + 1 = n by omega, show n - (n - 1) = 1 by omega, one_mul,
    Nat.descFactorial_self] at this
  exact this.symm

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] (τ : Fin j → GlobalFrames.series j P) (a₀ : Fin j)

lemma vector_const (hπ0 : constantCoeff (τ a₀) ≠ 0) :
    constantCoeff (coefficientVector τ (constantCoeff (τ a₀)) a₀) = 1 := by
  unfold coefficientVector; simp [inv_mul_cancel₀ hπ0]

lemma leadingTerm_const (hπ0 : constantCoeff (τ a₀) ≠ 0) :
    constantCoeff ((⇑(difference τ (constantCoeff (τ a₀))))^[p - 1] ((X a₀ : GlobalFrames.series j P) ^ (p - 1))) =
      ((p - 1).factorial : P) := by
  obtain ⟨r, hr⟩ := iterate_derivative_pow (difference τ (constantCoeff (τ a₀))) (X a₀ : GlobalFrames.series j P) (p - 1) (p - 1) le_rfl
  rw [hr, map_add, Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self, delta_X, map_mul, map_pow,
    vector_const τ a₀ hπ0, one_pow, mul_one, map_natCast, zero_add, map_mul, map_pow, constantCoeff_X,
    zero_pow (by omega), zero_mul, add_zero]

lemma sub_const_eq (hπ0 : constantCoeff (τ a₀) ≠ 0) (hp2 : 2 ≤ p) :
    constantCoeff ((⇑(difference τ (constantCoeff (τ a₀))))^[p - 2] ((X a₀ : GlobalFrames.series j P) ^ (p - 1))) = 0 ∧
    ∀ b, coeff (Finsupp.single b 1)
      ((⇑(difference τ (constantCoeff (τ a₀))))^[p - 2] ((X a₀ : GlobalFrames.series j P) ^ (p - 1))) =
        if b = a₀ then ((p - 1).factorial : P) else 0 := by
  obtain ⟨r, hr⟩ := iterate_derivative_pow (difference τ (constantCoeff (τ a₀))) (X a₀ : GlobalFrames.series j P) (p - 1) (p - 2)
    (by omega)
  rw [show p - 1 - (p - 2) = 1 by omega, show 1 + 1 = 2 by rfl, pow_one,
    show p - 2 = p - 1 - 1 by omega, descFactorial_pred (p - 1) (by omega)] at hr
  rw [show p - 2 = p - 1 - 1 by omega, hr]
  refine ⟨?_, fun b => ?_⟩
  · rw [map_add]; simp [constantCoeff_X]
  · rw [map_add, coeff_single_X_two_mul, add_zero,
      show (((p - 1).factorial : ℕ) : GlobalFrames.series j P) * X a₀ * (difference τ (constantCoeff (τ a₀)) (X a₀)) ^ (p - 1 - 1) =
        X a₀ * ((((p - 1).factorial : ℕ) : GlobalFrames.series j P) *
          (difference τ (constantCoeff (τ a₀)) (X a₀)) ^ (p - 1 - 1)) by ring,
      coeff_single_X_mul, delta_X]
    split_ifs
    · rw [map_mul, map_pow, vector_const τ a₀ hπ0, one_pow, mul_one, map_natCast]
    · rfl

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
