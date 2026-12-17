import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TaylorPowerSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis

variable {K : Type u} [Field K] {n : ℕ}

noncomputable def monomial (τ : Fin n → K) (f : Fin n → ℕ) : K := ∏ i, τ i ^ f i

lemma monomial_add (τ : Fin n → K) (f g : Fin n → ℕ) : monomial τ (f + g) = monomial τ f * monomial τ g := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

lemma monomial_smul (τ : Fin n → K) (c : ℕ) (f : Fin n → ℕ) : monomial τ (c • f) = monomial τ f ^ c := by
  simp [monomial, ← Finset.prod_pow, ← pow_mul, mul_comm]

lemma monomial_zero (τ : Fin n → K) : monomial τ 0 = 1 := by simp [monomial]

def CoeffsBoundedAt (v : Valuation K ℝ≥0) (τ : Fin n → K) (Q : MvPowerSeries (Fin n) K) (β : ℝ≥0) : Prop :=
  ∀ m : Fin n →₀ ℕ, v (MvPowerSeries.coeff m Q * monomial τ m) ≤ β

variable (v : Valuation K ℝ≥0) (τ : Fin n → K)

lemma coeffsBoundedAt_mul {A B : MvPowerSeries (Fin n) K} {α β : ℝ≥0} (hA : CoeffsBoundedAt v τ A α) (hB : CoeffsBoundedAt v τ B β) :
    CoeffsBoundedAt v τ (A * B) (α * β) := by
  classical
  intro m
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h : MvPowerSeries.coeff x.1 A * MvPowerSeries.coeff x.2 B * monomial τ m =
      (MvPowerSeries.coeff x.1 A * monomial τ x.1) * (MvPowerSeries.coeff x.2 B * monomial τ x.2) := by
    rw [← hx, Finsupp.coe_add, monomial_add]; ring
  rw [h, map_mul]
  exact mul_le_mul' (hA _) (hB _)

lemma coeffsBoundedAt_one : CoeffsBoundedAt v τ 1 1 := by
  classical
  intro m
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp [monomial_zero]
  · simp

lemma coeffsBoundedAt_pow {A : MvPowerSeries (Fin n) K} {α : ℝ≥0} (hA : CoeffsBoundedAt v τ A α) (j : ℕ) :
    CoeffsBoundedAt v τ (A ^ j) (α ^ j) := by
  induction j with
  | zero => simpa using coeffsBoundedAt_one v τ
  | succ j ih => rw [pow_succ, pow_succ]; exact coeffsBoundedAt_mul v τ ih hA

lemma coeffsBoundedAt_C_add_X (i : Fin n) : CoeffsBoundedAt v τ (MvPowerSeries.C (τ i) + MvPowerSeries.X i) (v (τ i)) := by
  classical
  intro m
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases h0 : m = 0
  · subst h0
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h; have h2 := congrArg (fun f => f i) h; simp at h2
    simp [hne, monomial_zero]
  · rw [if_neg h0, zero_add]
    split_ifs with h1
    · subst h1
      have hm : monomial τ ⇑(Finsupp.single i 1) = τ i := by
        simp only [monomial, Finsupp.single_apply]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      simp [hm]
    · simp

lemma coeffsBoundedAt_prod_C_add_X_pow (J : Fin n → ℕ) :
    CoeffsBoundedAt v τ (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) (v (monomial τ J)) := by
  have key : ∀ s : Finset (Fin n), CoeffsBoundedAt v τ (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i)
      (∏ i ∈ s, v (τ i) ^ J i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using coeffsBoundedAt_one v τ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact coeffsBoundedAt_mul v τ (coeffsBoundedAt_pow v τ (coeffsBoundedAt_C_add_X v τ a) _) ih
  have h := key Finset.univ
  simpa [monomial, map_prod] using h

end Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostOrthogonalPBasis
