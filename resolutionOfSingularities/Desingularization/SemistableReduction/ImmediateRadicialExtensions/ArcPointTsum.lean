import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TsumEvaluation
open scoped NNReal
open Filter

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem coeff_map_eq_familyCoeff (η : K →ₐ[k] P) (θ : K →ₐ[k] PowerSeries K) (g : K) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.map (η : K →+* P) (θ g)) = η (familyCoeff θ m g) := by
  rw [PowerSeries.coeff_map]; rfl

theorem arcPoint_eq_tsumEval (φ : K →ₐ[k] PowerSeries P) (b : P) (g : K) : arcPoint φ b g = tsumEval (φ g) b := rfl

variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

theorem gaussBound_map_of_approx (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc' : c' ≤ 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g) (g : K) :
    GaussBound Λ (PowerSeries.map (η : K →+* P) (θ g)) (v g) := by
  intro m
  rw [coeff_map_eq_familyCoeff]
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg harc.pos.le m
  have h1 := gaussBound_of_isConvergentArc v η φ Λ hη harc g m
  calc ‖η (familyCoeff θ m g)‖ * Λ ^ m
      ≤ max ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ ‖PowerSeries.coeff m (φ g)‖ * Λ ^ m := by
        apply mul_le_mul_of_nonneg_right _ hΛm
        simpa using IsUltrametricDist.norm_add_le_max
          (η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)) (PowerSeries.coeff m (φ g))
    _ = max (‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m)
          (‖PowerSeries.coeff m (φ g)‖ * Λ ^ m) := max_mul_of_nonneg _ _ hΛm
    _ ≤ v g := max_le ((hkey g m).trans (mul_le_of_le_one_left (by positivity) hc')) h1

theorem familyCoeff_mul_pow_lt_of_approx (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc' : c' < 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g) (g : K)
    (hg : g ≠ 0) (m : ℕ) (hm : 0 < m) : (v (familyCoeff θ m g) : ℝ) * Λ ^ m < v g := by
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg harc.pos.le m
  have hvg : 0 < (v g : ℝ) := by
    rw [NNReal.coe_pos, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff v).2 hg
  have h1 := harc.coeff_mul_pow_degree_lt g hg m hm
  rw [hη] at h1
  rw [← hη]
  calc ‖η (familyCoeff θ m g)‖ * Λ ^ m
      ≤ max ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ ‖PowerSeries.coeff m (φ g)‖ * Λ ^ m := by
        apply mul_le_mul_of_nonneg_right _ hΛm
        simpa using IsUltrametricDist.norm_add_le_max
          (η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)) (PowerSeries.coeff m (φ g))
    _ = max (‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m)
          (‖PowerSeries.coeff m (φ g)‖ * Λ ^ m) := max_mul_of_nonneg _ _ hΛm
    _ < v g := max_lt ((hkey g m).trans_lt (by nlinarith)) h1

theorem norm_tsumEval_map_sub_arcPoint_le [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc' : 0 ≤ c')
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, WeightedCoeffTendstoZero Λ (PowerSeries.map (η : K →+* P) (θ g))) (g : K) {b : P} (hb : ‖b‖ ≤ Λ) :
    ‖tsumEval (PowerSeries.map (η : K →+* P) (θ g)) b - arcPoint φ b g‖ ≤ c' * v g := by
  have hΛ := harc.pos.le
  rw [arcPoint_eq_tsumEval, ← tsumEval_sub hΛ (hnull g) (weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc g) hb]
  refine norm_tsumEval_le hΛ (by positivity) (fun m => ?_) hb
  rw [map_sub, coeff_map_eq_familyCoeff]
  exact hkey g m

theorem exists_familyCoeff_ge_of_isNonNullArc [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsConvergentArc η φ Λ) (hc0 : 0 ≤ c')
    (hc1 : c' < 1)
    (hkey : ∀ g m, ‖η (familyCoeff θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnn : IsNonNullArc η φ Λ) (Λ₁ : ℝ) (hΛ₁ : Λ < Λ₁) :
    ∃ g, g ≠ 0 ∧ ∃ m, 0 < m ∧ (v g : ℝ) ≤ v (familyCoeff θ m g) * Λ₁ ^ m := by
  by_contra hcon
  push Not at hcon
  have hΛ := harc.pos
  have hΛ₁0 : 0 < Λ₁ := hΛ.trans hΛ₁
  set r := Λ / Λ₁ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hΛ₁0).2 hΛ₁
  have hΛr : Λ = Λ₁ * r := by rw [hr]; field_simp
  obtain ⟨b, hb, hnear⟩ := hnn
  apply hnear
  refine ⟨max r c', max_lt hr1 hc1, fun h => ?_⟩
  show ‖arcPoint φ b h - η h‖ ≤ max r c' * ‖η h‖
  rw [hη, arcPoint_eq_tsumEval, ← tsumEval_C (η h) b, ← tsumEval_sub hΛ.le (weightedCoeffTendstoZero_of_isConvergentArc η φ Λ harc h) (weightedCoeffTendstoZero_C _) hb]
  have hmx : 0 ≤ max r c' := le_max_of_le_right hc0
  refine norm_tsumEval_le hΛ.le (by positivity) (fun m => ?_) hb
  have hΛm : 0 ≤ Λ ^ m := pow_nonneg hΛ.le m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [map_sub, PowerSeries.coeff_C, if_pos rfl, harc.const, sub_self, norm_zero, zero_mul]
    positivity
  rw [map_sub, PowerSeries.coeff_C, if_neg hm.ne', sub_zero]
  have h2 : ‖η (familyCoeff θ m h)‖ * Λ ^ m ≤ r * v h := by
    by_cases h0 : h = 0
    · simp [h0, familyCoeff]
    rw [hη, hΛr, mul_pow]
    have h3 := hcon h h0 m hm
    calc (v (familyCoeff θ m h) : ℝ) * (Λ₁ ^ m * r ^ m) = (v (familyCoeff θ m h) * Λ₁ ^ m) * r ^ m := by ring
      _ ≤ v h * r := mul_le_mul h3.le (pow_le_of_le_one hr0 hr1.le hm.ne') (by positivity)
          (by positivity)
      _ = r * v h := by ring
  calc ‖PowerSeries.coeff m (φ h)‖ * Λ ^ m
      ≤ max ‖PowerSeries.coeff m (φ h) - η (familyCoeff θ m h)‖ ‖η (familyCoeff θ m h)‖ * Λ ^ m := by
        apply mul_le_mul_of_nonneg_right _ hΛm
        simpa using IsUltrametricDist.norm_add_le_max
          (PowerSeries.coeff m (φ h) - η (familyCoeff θ m h)) (η (familyCoeff θ m h))
    _ = max (‖PowerSeries.coeff m (φ h) - η (familyCoeff θ m h)‖ * Λ ^ m) (‖η (familyCoeff θ m h)‖ * Λ ^ m) :=
        max_mul_of_nonneg _ _ hΛm
    _ ≤ max r c' * v h := by
        apply max_le
        · rw [norm_sub_rev]
          exact (hkey h m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs
