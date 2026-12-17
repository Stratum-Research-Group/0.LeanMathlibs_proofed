import Desingularization.LogResolution.UniformizationStates.TaylorMap
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {K : Type u} [Field K] {n : ℕ}

noncomputable def powProd (τ : Fin n → K) (f : Fin n → ℕ) : K := ∏ i, τ i ^ f i

lemma powProd_add (τ : Fin n → K) (f g : Fin n → ℕ) : powProd τ (f + g) = powProd τ f * powProd τ g := by
  simp [powProd, pow_add, Finset.prod_mul_distrib]

lemma powProd_smul (τ : Fin n → K) (c : ℕ) (f : Fin n → ℕ) : powProd τ (c • f) = powProd τ f ^ c := by
  simp [powProd, ← Finset.prod_pow, ← pow_mul, mul_comm]

lemma powProd_zero (τ : Fin n → K) : powProd τ 0 = 1 := by simp [powProd]

def IsCoeffBounded (v : Valuation K ℝ≥0) (τ : Fin n → K) (Q : MvPowerSeries (Fin n) K) (β : ℝ≥0) : Prop :=
  ∀ m : Fin n →₀ ℕ, v (MvPowerSeries.coeff m Q * powProd τ m) ≤ β

variable (v : Valuation K ℝ≥0) (τ : Fin n → K)

lemma isCoeffBounded_mul {A B : MvPowerSeries (Fin n) K} {α β : ℝ≥0} (hA : IsCoeffBounded v τ A α) (hB : IsCoeffBounded v τ B β) :
    IsCoeffBounded v τ (A * B) (α * β) := by
  classical
  intro m
  rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
  apply Valuation.map_sum_le
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h : MvPowerSeries.coeff x.1 A * MvPowerSeries.coeff x.2 B * powProd τ m =
      (MvPowerSeries.coeff x.1 A * powProd τ x.1) * (MvPowerSeries.coeff x.2 B * powProd τ x.2) := by
    rw [← hx, Finsupp.coe_add, powProd_add]; ring
  rw [h, map_mul]
  exact mul_le_mul' (hA _) (hB _)

lemma isCoeffBounded_one : IsCoeffBounded v τ 1 1 := by
  classical
  intro m
  rw [MvPowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp [powProd_zero]
  · simp

lemma isCoeffBounded_pow {A : MvPowerSeries (Fin n) K} {α : ℝ≥0} (hA : IsCoeffBounded v τ A α) (j : ℕ) :
    IsCoeffBounded v τ (A ^ j) (α ^ j) := by
  induction j with
  | zero => simpa using isCoeffBounded_one v τ
  | succ j ih => rw [pow_succ, pow_succ]; exact isCoeffBounded_mul v τ ih hA

lemma isCoeffBounded_C_add_X (i : Fin n) : IsCoeffBounded v τ (MvPowerSeries.C (τ i) + MvPowerSeries.X i) (v (τ i)) := by
  classical
  intro m
  rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X]
  by_cases h0 : m = 0
  · subst h0
    have hne : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h; have h2 := congrArg (fun f => f i) h; simp at h2
    simp [hne, powProd_zero]
  · rw [if_neg h0, zero_add]
    split_ifs with h1
    · subst h1
      have hm : powProd τ ⇑(Finsupp.single i 1) = τ i := by
        simp only [powProd, Finsupp.single_apply]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      simp [hm]
    · simp

lemma isCoeffBounded_prod_C_add_X_pow (J : Fin n → ℕ) :
    IsCoeffBounded v τ (∏ i, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i) (v (powProd τ J)) := by
  have key : ∀ s : Finset (Fin n), IsCoeffBounded v τ (∏ i ∈ s, (MvPowerSeries.C (τ i) + MvPowerSeries.X i) ^ J i)
      (∏ i ∈ s, v (τ i) ^ J i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isCoeffBounded_one v τ
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact isCoeffBounded_mul v τ (isCoeffBounded_pow v τ (isCoeffBounded_C_add_X v τ a) _) ih
  have h := key Finset.univ
  simpa [powProd, map_prod] using h

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor
