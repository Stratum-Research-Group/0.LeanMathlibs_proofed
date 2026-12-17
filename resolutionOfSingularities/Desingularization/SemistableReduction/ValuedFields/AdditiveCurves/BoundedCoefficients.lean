import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TaylorCoefficient
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds

variable {K : Type u} [Field K] {n : ℕ}

noncomputable def monomial (τ : Fin n → K) (f : Fin n → ℕ) : K := ∏ i, τ i ^ f i

lemma monotone_add (τ : Fin n → K) (f g : Fin n → ℕ) : monomial τ (f + g) = monomial τ f * monomial τ g := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

lemma monotone_smul (τ : Fin n → K) (c : ℕ) (f : Fin n → ℕ) : monomial τ (c • f) = monomial τ f ^ c := by
  simp [monomial, ← Finset.prod_pow, ← pow_mul, mul_comm]

lemma monotone_zero (τ : Fin n → K) : monomial τ 0 = 1 := by simp [monomial]

def HasBoundedCoeffs (v : Valuation K ℝ≥0) (τ : Fin n → K) (Q : MvPowerSeries (Fin n) K) (β : ℝ≥0) : Prop :=
  ∀ m : Fin n →₀ ℕ, v (MvPowerSeries.coeff m Q * monomial τ m) ≤ β

variable (v : Valuation K ℝ≥0) (τ : Fin n → K)

lemma bounded_mul {A B : MvPowerSeries (Fin n) K} {α β : ℝ≥0} (hA : HasBoundedCoeffs v τ A α) (hB : HasBoundedCoeffs v τ B β) :
    HasBoundedCoeffs v τ (A * B) (α * β) := by
  classical
  intro m
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have : MvPowerSeries.coeff x.1 A * MvPowerSeries.coeff x.2 B * monomial τ m =
      (MvPowerSeries.coeff x.1 A * monomial τ x.1) * (MvPowerSeries.coeff x.2 B * monomial τ x.2) := by
    rw [← hx, Finsupp.coe_add, monotone_add]; ring
  rw [this, map_mul]
  exact mul_le_mul' (hA _) (hB _)

lemma bounded_one : HasBoundedCoeffs v τ 1 1 := by
  classical
  intro m
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp [monotone_zero]
  · simp

lemma bounded_pow {A : MvPowerSeries (Fin n) K} {α : ℝ≥0} (hA : HasBoundedCoeffs v τ A α) (j : ℕ) :
    HasBoundedCoeffs v τ (A ^ j) (α ^ j) := by
  induction j with
  | zero => simpa using bounded_one v τ
  | succ j ih => rw [pow_succ, pow_succ]; exact bounded_mul v τ ih hA

lemma bounded_linearCombination (i : Fin n) : HasBoundedCoeffs v τ (MvPowerSeries.C (τ i) + MvPowerSeries.X i) (v (τ i)) := by
  classical
  intro m
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases h0 : m = 0
  · subst h0
    have : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h; have := congrArg (fun f => f i) h; simp at this
    simp [this, monotone_zero]
  · rw [if_neg h0, zero_add]
    split_ifs with h1
    · subst h1
      have : monomial τ ⇑(Finsupp.single i 1) = τ i := by
        simp only [monomial, Finsupp.single_apply]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      simp [this]
    · simp

lemma bounded_prod (J : Fin n → ℕ) :
    HasBoundedCoeffs v τ (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) (v (monomial τ J)) := by
  have key : ∀ s : Finset (Fin n), HasBoundedCoeffs v τ (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i)
      (∏ i ∈ s, v (τ i) ^ J i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using bounded_one v τ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact bounded_mul v τ (bounded_pow v τ (bounded_linearCombination v τ a) _) ih
  have := key Finset.univ
  simpa [monomial, map_prod] using this

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PowerSeriesBounds
