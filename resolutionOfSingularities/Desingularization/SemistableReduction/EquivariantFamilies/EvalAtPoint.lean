import Desingularization.SemistableReduction.EquivariantFamilies.SeriesWithCoeffsIn
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → F} {θ : ℝ} (hθ : 0 ≤ θ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ θ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hθ
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · have : ‖∏ i ∈ s, a i‖ ≤ 1 := by
        rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ha i
      nlinarith [hab j, norm_nonneg (a j - b j), norm_nonneg (∏ i ∈ s, a i)]
    · nlinarith [hb j, norm_nonneg (b j), norm_nonneg (∏ i ∈ s, a i - ∏ i ∈ s, b i)]

theorem norm_pow_sub_pow_le {a b : F} {θ : ℝ} (hθ : 0 ≤ θ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : ‖a - b‖ ≤ θ) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ θ := by
  have := norm_prod_sub_prod_le (Finset.range n) (a := fun _ => a) (b := fun _ => b) hθ
    (fun _ => ha) (fun _ => hb) (fun _ => hab)
  simpa using this

theorem norm_div_sub_div_le {x₁ x₂ y₁ y₂ : F} {θ : ℝ} (hθ : 0 ≤ θ) (h₁ : ‖x₁ - y₁‖ ≤ θ * ‖y₁‖)
    (h₂ : ‖x₂ - y₂‖ ≤ θ * ‖y₂‖) (hn : ‖x₂‖ = ‖y₂‖) :
    ‖x₁ / x₂ - y₁ / y₂‖ ≤ θ * ‖y₁ / y₂‖ := by
  by_cases hy : y₂ = 0
  · have : x₂ = 0 := norm_eq_zero.1 (by rw [hn, hy, norm_zero])
    simp [hy, this]
  have hx : x₂ ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy
  rw [div_sub_div _ _ hx hy, norm_div, norm_div, norm_mul, hn]
  have e : x₁ * y₂ - x₂ * y₁ = (x₁ - y₁) * y₂ - y₁ * (x₂ - y₂) := by ring
  rw [e]
  have hy' : 0 < ‖y₂‖ := norm_pos_iff.2 hy
  rw [div_le_iff₀ (mul_pos hy' hy'), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hy']
  have := (Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_sub_le_max_norm_sub ((x₁ - y₁) * y₂) 0 (y₁ * (x₂ - y₂)))
  rw [sub_zero, zero_sub, norm_neg, norm_mul, norm_mul] at this
  have h3 : max (‖x₁ - y₁‖ * ‖y₂‖) (‖y₁‖ * ‖x₂ - y₂‖) ≤ θ * ‖y₁‖ * ‖y₂‖ :=
    max_le (by nlinarith [norm_nonneg y₁]) (by nlinarith [norm_nonneg y₁])
  nlinarith [norm_nonneg y₁]

theorem norm_div_sub_div_lt {x₁ x₂ y₁ y₂ : F} (h₁ : ‖x₁ - y₁‖ < ‖y₁‖) (h₂ : ‖x₂ - y₂‖ < ‖y₂‖) :
    ‖x₁ / x₂ - y₁ / y₂‖ < ‖y₁ / y₂‖ := by
  have hy₁ : y₁ ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h₁; exact (norm_nonneg _).not_gt h₁
  have hy₂ : y₂ ≠ 0 := by
    rintro rfl; simp only [sub_zero, norm_zero] at h₂; exact (norm_nonneg _).not_gt h₂
  have hn : ‖x₂‖ = ‖y₂‖ := Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt h₂
  have hx : x₂ ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact norm_ne_zero_iff.2 hy₂
  set θ := max (‖x₁ - y₁‖ / ‖y₁‖) (‖x₂ - y₂‖ / ‖y₂‖)
  have hp₁ : 0 < ‖y₁‖ := norm_pos_iff.2 hy₁
  have hp₂ : 0 < ‖y₂‖ := norm_pos_iff.2 hy₂
  have hθ : θ < 1 := max_lt ((div_lt_one hp₁).2 h₁) ((div_lt_one hp₂).2 h₂)
  have h1 : ‖x₁ - y₁‖ ≤ θ * ‖y₁‖ := by
    rw [← div_le_iff₀ hp₁]; exact le_max_left _ _
  have h2 : ‖x₂ - y₂‖ ≤ θ * ‖y₂‖ := by
    rw [← div_le_iff₀ hp₂]; exact le_max_right _ _
  have := norm_div_sub_div_le (le_max_of_le_left (div_nonneg (norm_nonneg _) hp₁.le)) h1 h2 hn
  have hq : 0 < ‖y₁ / y₂‖ := norm_pos_iff.2 (div_ne_zero hy₁ hy₂)
  nlinarith

end

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ}

noncomputable def evalAtPoint (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) : MvPolynomial (Fin N) K →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  eval₂Hom (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c

theorem evalAtPoint_apply (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (p : MvPolynomial (Fin N) K) :
    evalAtPoint Q c p = eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c p := rfl

theorem evalAtPoint_C (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (a : K) : evalAtPoint Q c (C a) = Q a := by
  rw [evalAtPoint_apply, eval₂_C]; rfl

theorem evalAtPoint_X (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (i : Fin N) : evalAtPoint Q c (X i) = c i := by
  rw [evalAtPoint_apply, eval₂_X]

theorem norm_evalAtPoint_sub_le {Q₀ Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₀ c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h₀ : Desingularization.AbsorbingWords.IsGaussPoint Q₀ c₀) (hQ₀ : ∀ f, ‖Q₀ f‖ = v f) (hQ₁ : ∀ f, ‖Q₁ f‖ = v f)
    (hc₁ : ∀ i, ‖c₁ i‖ ≤ 1) (hc₂ : ∀ i, ‖c₂ i‖ ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ f, ‖Q₁ f - Q₂ f‖ ≤ θ * v f) (hc : ∀ i, ‖c₁ i - c₂ i‖ ≤ θ)
    (p : MvPolynomial (Fin N) K) : ‖evalAtPoint Q₁ c₁ p - evalAtPoint Q₂ c₂ p‖ ≤ θ * ‖evalAtPoint Q₀ c₀ p‖ := by
  rw [evalAtPoint_apply, evalAtPoint_apply, evalAtPoint_apply, Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hθ (norm_nonneg _)) fun m _ => ?_
  have hv : v (p.coeff m) ≤ ‖eval₂ (Q₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c₀ p‖ := (hQ₀ _).symm.trans_le (h₀.2 p m)
  have hM : ‖∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i‖ ≤ θ :=
    norm_prod_sub_prod_le _ hθ (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc₁ i))
      (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hc₂ i))
      (fun i => norm_pow_sub_pow_le hθ (hc₁ i) (hc₂ i) (hc i) _)
  have hM2 : ‖∏ i, c₂ i ^ m i‖ ≤ 1 := Desingularization.AbsorbingWords.GaussPointIsometries.norm_prod_pow_le_one hc₂ m
  have e : Q₁ (p.coeff m) * ∏ i, c₁ i ^ m i - Q₂ (p.coeff m) * ∏ i, c₂ i ^ m i =
      Q₁ (p.coeff m) * (∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i) +
        (Q₁ (p.coeff m) - Q₂ (p.coeff m)) * ∏ i, c₂ i ^ m i := by ring
  change ‖Q₁ (p.coeff m) * ∏ i, c₁ i ^ m i - Q₂ (p.coeff m) * ∏ i, c₂ i ^ m i‖ ≤ _
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · rw [hQ₁]
    nlinarith [norm_nonneg (∏ i, c₁ i ^ m i - ∏ i, c₂ i ^ m i), (v.nonneg (p.coeff m))]
  · have := hQ (p.coeff m)
    nlinarith [norm_nonneg (Q₁ (p.coeff m) - Q₂ (p.coeff m)), norm_nonneg (∏ i, c₂ i ^ m i),
      v.nonneg (p.coeff m)]

variable (U : MvPolynomial (Fin N) K)

noncomputable def awayLift (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : evalAtPoint Q c U ≠ 0) :
    Localization.Away U →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
  IsLocalization.Away.lift U (g := evalAtPoint Q c) (isUnit_iff_ne_zero.2 h)

theorem awayLift_algebraMap (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : evalAtPoint Q c U ≠ 0)
    (p : MvPolynomial (Fin N) K) :
    awayLift U Q c h (algebraMap _ (Localization.Away U) p) = evalAtPoint Q c p :=
  IsLocalization.Away.lift_eq _ _ _

theorem exists_mul_pow_eq_algebraMap (r : Localization.Away U) : ∃ (p : MvPolynomial (Fin N) K) (n : ℕ),
    r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p := by
  obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers U) r
  exact ⟨p, n, IsLocalization.mk'_spec _ _ _⟩

theorem awayLift_mul_pow (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (h : evalAtPoint Q c U ≠ 0)
    {r : Localization.Away U} {p : MvPolynomial (Fin N) K} {n : ℕ}
    (e : r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p) :
    awayLift U Q c h r * evalAtPoint Q c U ^ n = evalAtPoint Q c p := by
  have := congrArg (awayLift U Q c h) e
  rwa [map_mul, awayLift_algebraMap, awayLift_algebraMap, map_pow] at this

theorem norm_awayLift {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {h : evalAtPoint Q c U ≠ 0}
    (hU : ‖evalAtPoint Q c U‖ = 1) {r : Localization.Away U} {p : MvPolynomial (Fin N) K} {n : ℕ}
    (e : r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p) :
    ‖awayLift U Q c h r‖ = ‖evalAtPoint Q c p‖ := by
  have := congrArg norm (awayLift_mul_pow U Q c h e)
  rwa [norm_mul, norm_pow, hU, one_pow, mul_one] at this

theorem eq_awayLift {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {h : evalAtPoint Q c U ≠ 0}
    {φ : Localization.Away U → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hφ : ∀ (r : Localization.Away U) (p : MvPolynomial (Fin N) K) (n : ℕ),
      r * algebraMap _ (Localization.Away U) (U ^ n) = algebraMap _ _ p →
        φ r * evalAtPoint Q c U ^ n = evalAtPoint Q c p) (r : Localization.Away U) : φ r = awayLift U Q c h r := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := hφ r p n e
  rw [← awayLift_mul_pow U Q c h e] at h1
  exact mul_right_cancel₀ (pow_ne_zero n h) h1

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
