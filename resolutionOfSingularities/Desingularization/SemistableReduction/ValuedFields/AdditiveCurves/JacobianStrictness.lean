import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AlternatingBinomialSeries
open scoped NNReal
open PowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem isNull_one (ρ : ℝ≥0) : IsNull v ρ (1 : PowerSeries K) := fun ε hε =>
  ⟨1, fun m hm => by
    have : m ≠ 0 := by omega
    simp [weight, coeff_one, this, hε]⟩

theorem isNull_neg {ρ : ℝ≥0} {f : PowerSeries K} (hf : IsNull v ρ f) : IsNull v ρ (-f) := fun ε hε => by
  obtain ⟨N, hN⟩ := hf ε hε
  exact ⟨N, fun m hm => by simpa [weight, v.map_neg] using hN m hm⟩

theorem isNull_sum {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K)
    (h : ∀ i ∈ s, IsNull v ρ (f i)) : IsNull v ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun ε hε => ⟨0, fun m _ => by simp [weight, hε]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNull_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem isNull_prod {ι : Type*} (s : Finset ι) {ρ : ℝ≥0} (f : ι → PowerSeries K)
    (h : ∀ i ∈ s, IsNull v ρ (f i)) : IsNull v ρ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNull_one ρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isNull_mul (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem isNull_det {n : ℕ} {ρ : ℝ≥0} (M : Matrix (Fin n) (Fin n) (PowerSeries K))
    (h : ∀ i j, IsNull v ρ (M i j)) : IsNull v ρ M.det := by
  rw [Matrix.det_apply]
  refine isNull_sum _ _ (fun σ _ => ?_)
  have hp := isNull_prod Finset.univ (fun i => M (σ i) i) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact isNull_neg hp

theorem weight_C_mul (ρ : ℝ≥0) (a : K) (f : PowerSeries K) (m : ℕ) :
    weight v ρ (C a * f) m = v a * weight v ρ f m := by
  simp [weight, coeff_C_mul, mul_assoc]

theorem isNull_C_mul {ρ : ℝ≥0} (a : K) {f : PowerSeries K} (hf : IsNull v ρ f) : IsNull v ρ (C a * f) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf (ε / (v a + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun m hm => ?_⟩
  rw [weight_C_mul]
  calc v a * weight v ρ f m ≤ (v a + 1) * weight v ρ f m := mul_le_mul_of_nonneg_right (by simp) zero_le
    _ < (v a + 1) * (ε / (v a + 1)) := mul_lt_mul_of_pos_left (hN m hm) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem weight_derivativeP_le {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (totalDegree T j x) * v (τ j) ≤ c ^ 2 * v x) (ρ : ℝ≥0) (j : Fin n)
    (f : PowerSeries K) (m : ℕ) : weight v ρ (polynomialDegree T j f) m ≤ c ^ 2 / v (τ j) * weight v ρ f m := by
  have hv : 0 < v (τ j) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 j))
  rw [weight, weight, coeff_derivativeP, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hv]
  exact hT1 j _

theorem isNull_derivativeP {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (totalDegree T j x) * v (τ j) ≤ c ^ 2 * v x) {ρ : ℝ≥0} (j : Fin n)
    {f : PowerSeries K} (hf : IsNull v ρ f) : IsNull v ρ (polynomialDegree T j f) := by
  intro ε hε
  set a := c ^ 2 / v (τ j) + 1
  obtain ⟨N, hN⟩ := hf (ε / a) (div_pos hε (by positivity))
  refine ⟨N, fun m hm => (weight_derivativeP_le hτ0 hT1 ρ j f m).trans_lt ?_⟩
  calc c ^ 2 / v (τ j) * weight v ρ f m ≤ a * weight v ρ f m :=
        mul_le_mul_of_nonneg_right (by simp [a]) zero_le
    _ < a * (ε / a) := mul_lt_mul_of_pos_left (hN m hm) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

theorem derivativeP_C (j : Fin n) (a : K) : polynomialDegree T j (C a) = C (totalDegree T j a) := by
  ext m; rw [coeff_derivativeP, coeff_C, coeff_C]; split_ifs <;> simp

variable (T) in
noncomputable def jacobianIdeal (θ : K →ₐ[k] PowerSeries K) (τ : Fin n → K) : Matrix (Fin n) (Fin n) (PowerSeries K) :=
  fun i j => C (τ j / τ i) * polynomialDegree T j (θ (τ i))

theorem isStrict_det_jacobian (θ : K →ₐ[k] PowerSeries K) (hconst : ∀ g, coeff 0 (θ g) = g)
    {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    {Λ c c0 : ℝ≥0} (hinZ : ∀ g m, weight v Λ (θ g) m ≤ v g)
    (hgrp : ∀ g l m, v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) *
      coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g)
    (hT1 : ∀ j x, v (totalDegree T j x) * v (τ j) ≤ c ^ 2 * v x)
    (hch : ∀ j g, polynomialDegree T j (θ g) = ∑ i, θ (totalDegree T i g) * polynomialDegree T j (θ (τ i)))
    (hnM : ∀ i k l, IsNull v Λ (θ (totalDegree T k (coeff l (θ (τ i))))))
    (hnτ : ∀ i, IsNull v Λ (θ (τ i))) (hs : c ^ 2 * c0 < 1) :
    IsStrict v Λ (jacobianIdeal T θ τ).det := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  let Mn : Matrix (Fin n) (Fin n) (PowerSeries K) :=
    fun i k => C (τ k / τ i) * xi θ (polynomialDegree T k (θ (τ i)))
  let E : Matrix (Fin n) (Fin n) (PowerSeries K) :=
    fun i j => C (τ j / τ i) * polynomialDegree T j (xi θ (θ (τ i)) - C (τ i))
  have hNE : Mn * jacobianIdeal T θ τ = 1 + E := by
    ext i j
    rw [Matrix.mul_apply, Matrix.add_apply]
    simp only [Mn, jacobianIdeal, E, derivativeP_sub, derivativeP_C, derivativeT_tau hτ, mul_sub]
    have hX := derivativeP_xi (T := T) θ (fun i j => polynomialDegree T j (θ (τ i))) j (hch j) (θ (τ i))
    have h1 : ∀ x, C (τ x / τ i) * xi θ (polynomialDegree T x (θ (τ i))) * (C (τ j / τ x) * polynomialDegree T j (θ (τ x))) =
        C (τ j / τ i) * (xi θ (polynomialDegree T x (θ (τ i))) * polynomialDegree T j (θ (τ x))) := by
      intro x
      have : τ x / τ i * (τ j / τ x) = τ j / τ i := by field_simp [hτ0 x, hτ0 i]
      rw [← this, map_mul]; ring
    simp only [h1, ← Finset.mul_sum]
    rw [← hX]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply, div_self (hτ0 i)]
    · simp [Matrix.one_apply, hij]
  have hE : ∀ i j, initialIdeal v Λ (c ^ 2 * c0) (E i j) := by
    intro i j
    have hx := initialTerm_xi_theta θ hconst Λ c0 hgrp (τ i)
    refine ⟨by
      show coeff 0 (C _ * polynomialDegree T j _) = 0
      rw [coeff_C_mul, coeff_derivativeP, hx.1, map_zero, mul_zero], fun m => ?_⟩
    simp only [E]
    rw [weight_C_mul, map_div₀]
    calc v (τ j) / v (τ i) * weight v Λ (polynomialDegree T j (xi θ (θ (τ i)) - C (τ i))) m
        ≤ v (τ j) / v (τ i) * (c ^ 2 / v (τ j) * (c0 * v (τ i))) :=
          mul_le_mul_of_nonneg_left ((weight_derivativeP_le hτ0 hT1 Λ j _ m).trans
            (mul_le_mul_of_nonneg_left (hx.2 m) zero_le)) zero_le
      _ = c ^ 2 * c0 := by field_simp [(hvτ i).ne', (hvτ j).ne']
  have hdetN : IsStrict v Λ (Mn * jacobianIdeal T θ τ).det := by
    rw [hNE]; exact isStrict_of_initialTerm hs (det_near_one (le_of_lt hs) E hE)
  rw [Matrix.det_mul, mul_comm] at hdetN
  have hnullJ : ∀ i j, IsNull v Λ (jacobianIdeal T θ τ i j) := fun i j =>
    isNull_C_mul _ (isNull_derivativeP hτ0 hT1 j (hnτ i))
  have hnullM : ∀ i k, IsNull v Λ (Mn i k) := by
    intro i k
    refine isNull_C_mul _ (isNull_xi θ Λ _ (fun l => by rw [coeff_derivativeP]; exact hnM i k l)
      (fun l => v (coeff l (polynomialDegree T k (θ (τ i))))) (fun l m => hinZ _ m) ?_)
    intro ε hε
    obtain ⟨L, hL⟩ := hnτ i (ε / (c ^ 2 / v (τ k) + 1)) (div_pos hε (by positivity))
    refine ⟨L, fun l hl => ?_⟩
    rw [coeff_derivativeP]
    have h1 := weight_derivativeP_le hτ0 hT1 Λ k (θ (τ i)) l
    rw [weight, coeff_derivativeP] at h1
    calc v (totalDegree T k (coeff l (θ (τ i)))) * Λ ^ l ≤ c ^ 2 / v (τ k) * weight v Λ (θ (τ i)) l := h1
      _ ≤ (c ^ 2 / v (τ k) + 1) * weight v Λ (θ (τ i)) l :=
          mul_le_mul_of_nonneg_right (by simp) zero_le
      _ < (c ^ 2 / v (τ k) + 1) * (ε / (c ^ 2 / v (τ k) + 1)) :=
          mul_lt_mul_of_pos_left (hL l hl) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact isStrict_of_mul (isNull_det _ hnullJ) (isNull_det _ hnullM) hdetN

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
