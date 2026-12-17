import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlternatingSubstSeries
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem weightedCoeffTendstoZero_one (ρ : ℝ≥0) : WeightedCoeffTendstoZero v ρ (1 : PowerSeries K) := fun ε hε =>
  ⟨1, fun m hm => by
    have : m ≠ 0 := by omega
    simp [weightedCoeff, coeff_one, this, hε]⟩

theorem weightedCoeffTendstoZero_neg {ρ : ℝ≥0} {f : PowerSeries K} (hf : WeightedCoeffTendstoZero v ρ f) : WeightedCoeffTendstoZero v ρ (-f) := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun m hm => by simpa [weightedCoeff, v.map_neg] using hN m hm⟩

theorem weightedCoeffTendstoZero_sum {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K)
    (h : ∀ i ∈ s, WeightedCoeffTendstoZero v ρ (f i)) : WeightedCoeffTendstoZero v ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun ε hε => ⟨0, fun m _ => by simp [weightedCoeff, hε]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact weightedCoeffTendstoZero_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem weightedCoeffTendstoZero_prod {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K)
    (h : ∀ i ∈ s, WeightedCoeffTendstoZero v ρ (f i)) : WeightedCoeffTendstoZero v ρ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffTendstoZero_one ρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact weightedCoeffTendstoZero_mul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem weightedCoeffTendstoZero_det {n : ℕ} {ρ : ℝ≥0} (M : Matrix (Fin n) (Fin n) (PowerSeries K))
    (h : ∀ i j, WeightedCoeffTendstoZero v ρ (M i j)) : WeightedCoeffTendstoZero v ρ M.det := by
  rw [Matrix.det_apply]
  refine weightedCoeffTendstoZero_sum _ _ (fun σ _ => ?_)
  have hp := weightedCoeffTendstoZero_prod Finset.univ (fun i => M (σ i) i) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact weightedCoeffTendstoZero_neg hp

theorem weightedCoeff_C_mul (ρ : ℝ≥0) (a : K) (f : PowerSeries K) (m : ℕ) :
    weightedCoeff v ρ (C a * f) m = v a * weightedCoeff v ρ f m := by
  simp [weightedCoeff, coeff_C_mul, mul_assoc]

theorem weightedCoeffTendstoZero_C_mul {ρ : ℝ≥0} (a : K) {f : PowerSeries K} (hf : WeightedCoeffTendstoZero v ρ f) : WeightedCoeffTendstoZero v ρ (C a * f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / (v a + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun m hm => ?_⟩
  rw [weightedCoeff_C_mul]
  calc v a * weightedCoeff v ρ f m ≤ (v a + 1) * weightedCoeff v ρ f m := mul_le_mul_of_nonneg_right (by simp) zero_le
    _ < (v a + 1) * (ε / (v a + 1)) := mul_lt_mul_of_pos_left (hN m hm) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem weightedCoeff_coeffwiseDerivative_le {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (taylorPartialDeriv T j x) * v (τ j) ≤ c ^ 2 * v x) (ρ : ℝ≥0) (j : Fin n)
    (f : PowerSeries K) (m : ℕ) : weightedCoeff v ρ (coeffwiseDerivative T j f) m ≤ c ^ 2 / v (τ j) * weightedCoeff v ρ f m := by
  have hv : 0 < v (τ j) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 j))
  rw [weightedCoeff, weightedCoeff, coeff_coeffwiseDerivative, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  exact hT1 j _

theorem weightedCoeffTendstoZero_coeffwiseDerivative {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (taylorPartialDeriv T j x) * v (τ j) ≤ c ^ 2 * v x) {ρ : ℝ≥0} (j : Fin n)
    {f : PowerSeries K} (hf : WeightedCoeffTendstoZero v ρ f) : WeightedCoeffTendstoZero v ρ (coeffwiseDerivative T j f) := by
  intro ε hε
  set a := c ^ 2 / v (τ j) + 1
  obtain ⟨N, hN⟩ := hf (ε / a) (div_pos hε (by positivity))
  refine ⟨N, fun m hm => (weightedCoeff_coeffwiseDerivative_le hτ0 hT1 ρ j f m).trans_lt ?_⟩
  calc c ^ 2 / v (τ j) * weightedCoeff v ρ f m ≤ a * weightedCoeff v ρ f m :=
        mul_le_mul_of_nonneg_right (by simp [a]) zero_le
    _ < a * (ε / a) := mul_lt_mul_of_pos_left (hN m hm) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

theorem coeffwiseDerivative_C (j : Fin n) (a : K) : coeffwiseDerivative T j (C a) = C (taylorPartialDeriv T j a) := by
  ext m; rw [coeff_coeffwiseDerivative, coeff_C, coeff_C]; split_ifs <;> simp

variable (T) in
noncomputable def normalizedJacobian (θ : K →ₐ[k] PowerSeries K) (τ : Fin n → K) : Matrix (Fin n) (Fin n) (PowerSeries K) :=
  fun i j => C (τ j / τ i) * coeffwiseDerivative T j (θ (τ i))

theorem constantCoeffStrictlyDominates_det_normalizedJacobian (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, coeff 0 (θ g) = g)
    {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    {Λ c c0 : ℝ≥0} (hinZ : ∀ g m, weightedCoeff v Λ (θ g) m ≤ v g)
    (hgrp : ∀ g l m, v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) *
      coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g)
    (hT1 : ∀ j x, v (taylorPartialDeriv T j x) * v (τ j) ≤ c ^ 2 * v x)
    (hch : ∀ j g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorPartialDeriv T i g) * coeffwiseDerivative T j (θ (τ i)))
    (hnM : ∀ i k l, WeightedCoeffTendstoZero v Λ (θ (taylorPartialDeriv T k (coeff l (θ (τ i))))))
    (hnτ : ∀ i, WeightedCoeffTendstoZero v Λ (θ (τ i))) (hs : c ^ 2 * c0 < 1) :
    ConstantCoeffStrictlyDominates v Λ (normalizedJacobian T θ τ).det := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  let Mn : Matrix (Fin n) (Fin n) (PowerSeries K) :=
    fun i k => C (τ k / τ i) * alternatingSubstSeries θ (coeffwiseDerivative T k (θ (τ i)))
  let E : Matrix (Fin n) (Fin n) (PowerSeries K) :=
    fun i j => C (τ j / τ i) * coeffwiseDerivative T j (alternatingSubstSeries θ (θ (τ i)) - C (τ i))
  have hNE : Mn * normalizedJacobian T θ τ = 1 + E := by
    ext i j
    rw [Matrix.mul_apply, Matrix.add_apply]
    simp only [Mn, normalizedJacobian, E, coeffwiseDerivative_sub, coeffwiseDerivative_C, taylorPartialDeriv_basis_eq_ite hτ, mul_sub]
    have hX := coeffwiseDerivative_alternatingSubstSeries (T := T) θ (fun i j => coeffwiseDerivative T j (θ (τ i))) j (hch j) (θ (τ i))
    have h1 : ∀ x, C (τ x / τ i) * alternatingSubstSeries θ (coeffwiseDerivative T x (θ (τ i))) * (C (τ j / τ x) * coeffwiseDerivative T j (θ (τ x))) =
        C (τ j / τ i) * (alternatingSubstSeries θ (coeffwiseDerivative T x (θ (τ i))) * coeffwiseDerivative T j (θ (τ x))) := by
      intro x
      have : τ x / τ i * (τ j / τ x) = τ j / τ i := by field_simp [hτ0 x, hτ0 i]
      rw [← this, map_mul]; ring
    simp only [h1, ← Finset.mul_sum]
    rw [← hX]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply, div_self (hτ0 i)]
    · simp [Matrix.one_apply, hij]
  have hE : ∀ i j, SmallZeroConstantCoeff v Λ (c ^ 2 * c0) (E i j) := by
    intro i j
    have hx := smallZeroConstantCoeff_alternatingSubstSeries_sub_C θ hconst Λ c0 hgrp (τ i)
    refine ⟨by
      show coeff 0 (C _ * coeffwiseDerivative T j _) = 0
      rw [coeff_C_mul, coeff_coeffwiseDerivative, hx.1, map_zero, mul_zero], fun m => ?_⟩
    simp only [E]
    rw [weightedCoeff_C_mul, map_div₀]
    calc v (τ j) / v (τ i) * weightedCoeff v Λ (coeffwiseDerivative T j (alternatingSubstSeries θ (θ (τ i)) - C (τ i))) m
        ≤ v (τ j) / v (τ i) * (c ^ 2 / v (τ j) * (c0 * v (τ i))) :=
          mul_le_mul_of_nonneg_left ((weightedCoeff_coeffwiseDerivative_le hτ0 hT1 Λ j _ m).trans
            (mul_le_mul_of_nonneg_left (hx.2 m) zero_le)) zero_le
      _ = c ^ 2 * c0 := by field_simp [(hvτ i).ne', (hvτ j).ne']
  have hdetN : ConstantCoeffStrictlyDominates v Λ (Mn * normalizedJacobian T θ τ).det := by
    rw [hNE]; exact constantCoeffStrictlyDominates_of_smallZeroConstantCoeff hs (smallZeroConstantCoeff_det_one_add_sub_one (le_of_lt hs) E hE)
  rw [Matrix.det_mul, mul_comm] at hdetN
  have hnullJ : ∀ i j, WeightedCoeffTendstoZero v Λ (normalizedJacobian T θ τ i j) := fun i j =>
    weightedCoeffTendstoZero_C_mul _ (weightedCoeffTendstoZero_coeffwiseDerivative hτ0 hT1 j (hnτ i))
  have hnullM : ∀ i k, WeightedCoeffTendstoZero v Λ (Mn i k) := by
    intro i k
    refine weightedCoeffTendstoZero_C_mul _ (weightedCoeffTendstoZero_alternatingSubstSeries θ Λ _ (fun l => by rw [coeff_coeffwiseDerivative]; exact hnM i k l)
      (fun l => v (coeff l (coeffwiseDerivative T k (θ (τ i))))) (fun l m => hinZ _ m) ?_)
    intro ε hε
    obtain ⟨L, hL⟩ := hnτ i (ε / (c ^ 2 / v (τ k) + 1)) (div_pos hε (by positivity))
    refine ⟨L, fun l hl => ?_⟩
    rw [coeff_coeffwiseDerivative]
    have h1 := weightedCoeff_coeffwiseDerivative_le hτ0 hT1 Λ k (θ (τ i)) l
    rw [weightedCoeff, coeff_coeffwiseDerivative] at h1
    calc v (taylorPartialDeriv T k (coeff l (θ (τ i)))) * Λ ^ l ≤ c ^ 2 / v (τ k) * weightedCoeff v Λ (θ (τ i)) l := h1
      _ ≤ (c ^ 2 / v (τ k) + 1) * weightedCoeff v Λ (θ (τ i)) l :=
          mul_le_mul_of_nonneg_right (by simp) zero_le
      _ < (c ^ 2 / v (τ k) + 1) * (ε / (c ^ 2 / v (τ k) + 1)) :=
          mul_lt_mul_of_pos_left (hL l hl) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact constantCoeffStrictlyDominates_left_of_mul (weightedCoeffTendstoZero_det _ hnullJ) (weightedCoeffTendstoZero_det _ hnullM) hdetN

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
