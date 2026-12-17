import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DisplacementDerivation
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (π : P)

noncomputable def differenceQuotient (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - f)

noncomputable def differenceError (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := differenceQuotient τ π f - displacementDerivation τ π f

lemma monomialSubst_X_eq_monomial (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I = ((MvPolynomial.monomial I (1 : P) : MvPolynomial (Fin j) P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (MvPolynomial.monomial I (1 : P))
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self, MvPolynomial.aeval_monomial, (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map_one, one_mul] at this
  rw [this]; rfl

lemma comp_monomialSubst_X (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I := by
  rw [monomialSubst_X_eq_monomial, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, MvPolynomial.aeval_monomial, (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).map_one, one_mul]
  rfl

variable {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_coeff_differenceError_monomial_le (I J : Fin j →₀ ℕ) :
    ‖coeff J (differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I))‖ ≤ ‖π‖ := by
  obtain ⟨-, -, R, hR, hRe⟩ := isSecondOrderPerturbation_monomialSubst τ π hπ0 hπ1 (fun m => (hτ m).1) hd I
  have : differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) = C π * R := by
    unfold differenceError differenceQuotient
    rw [comp_monomialSubst_X, hRe]
    have e : C π⁻¹ * (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I + C π * displacementDerivation τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) +
        C (π ^ 2) * R - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) =
        C (π⁻¹ * π) * displacementDerivation τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) + C (π⁻¹ * π ^ 2) * R := by
      simp only [map_mul]; ring
    rw [e, inv_mul_cancel₀ hπ0, map_one, one_mul, pow_two, ← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
    ring
  rw [this, coeff_C_mul, norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])

omit hd in
lemma differenceQuotient_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    differenceQuotient τ π (f + g) = differenceQuotient τ π f + differenceQuotient τ π g := by
  unfold differenceQuotient; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 hf hg]; ring

omit hd in
lemma differenceError_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    differenceError τ π (f + g) = differenceError τ π f + differenceError τ π g := by
  unfold differenceError; rw [differenceQuotient_add τ π hτ hρ0 hρ1 hπ0 hπ1 hf hg, map_add]; ring

omit hτ hρ0 hρ1 hπ0 hπ1 hd in
lemma differenceError_C_mul (a : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : differenceError τ π (C a * f) = C a * differenceError τ π f := by
  unfold differenceError differenceQuotient
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, Derivation.leibniz, displacementDerivation_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; ring

lemma norm_coeff_differenceError_polynomial_le (q : MvPolynomial (Fin j) P) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ I, ‖MvPolynomial.coeff I q‖ ≤ M) (J : Fin j →₀ ℕ) :
    ‖coeff J (differenceError τ π (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))‖ ≤ ‖π‖ * M := by
  classical
  have hq' : (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ I ∈ q.support, C (MvPolynomial.coeff I q) *
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I := by
    conv_lhs => rw [q.as_sum]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, monomialSubst_X_eq_monomial, ← MvPolynomial.coe_C,
      ← MvPolynomial.coe_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hb : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (MvPolynomial.coeff I q) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) :=
    fun I => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (by rw [monomialSubst_X_eq_monomial]; exact ⟨1, fun K => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]; split_ifs <;> simp⟩)
  have hsum : ∀ s : Finset (Fin j →₀ ℕ), differenceError τ π (∑ I ∈ s, C (MvPolynomial.coeff I q) *
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) I) =
      ∑ I ∈ s, C (MvPolynomial.coeff I q) * differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differenceError, differenceQuotient, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
    | insert b s hbs ih =>
      rw [Finset.sum_insert hbs, Finset.sum_insert hbs, differenceError_add τ π hτ hρ0 hρ1 hπ0 hπ1 (hb b)
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => hb I), ih, differenceError_C_mul]
  rw [hq', hsum]
  refine norm_coeff_sum_le _ _ (mul_nonneg (norm_nonneg _) hM) (fun I _ K => ?_) J
  rw [coeff_C_mul, norm_mul, mul_comm]
  exact mul_le_mul (norm_coeff_differenceError_monomial_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd I K) (hq I) (norm_nonneg _) (norm_nonneg _)

end


section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (π : P)
variable {ρ : ℝ} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_coeff_differenceError_sub_truncation_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) (K : ℕ) :
    ‖coeff J (differenceError τ π (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox (J.degree + K) f))‖ ≤
      max (‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1))) (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K) := by
  classical
  set N := J.degree + K
  set t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f
  have hA := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  have hb : ∀ I, ‖coeff I t‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_sub_truncBox_le N f I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)
  have hFt : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm f) (N + 1) t := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_of_hasOrderAtLeast hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox N f) hρ0
  have hJt : coeff J t = 0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_sub_truncBox N f J (by omega)
  have h1 : ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ t)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1) := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ hρ0 hρ1.le hA hFt J
    rwa [show N + 1 - J.degree = K + 1 by omega] at this
  have h2 : ‖coeff J (displacementDerivation τ π t)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K := by
    rw [displacementDerivation_apply, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA (pow_nonneg hρ0 _))
      (fun c _ => ?_)
    have hc : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ 1 0 (displacementCoeff τ π c) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (isIntegral_displacementCoeff τ π hπ0 (fun m => (hτ m).1) hd c)
    have hp : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow ρ (Desingularization.NonarchimedeanAnalysis.supNorm f) N (MvPowerSeries.pderiv (R := P) c t) := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow.formalPartialDeriv (by simpa using hFt) c
    have := (hc.mul hp hρ0 hρ1.le zero_le_one hA) J
    rw [one_mul, zero_add, show N - J.degree = K by omega] at this
    exact this
  unfold differenceError differenceQuotient
  rw [map_sub, coeff_C_mul, map_sub, hJt, sub_zero]
  refine le_trans (norm_sub_le_max _ _) (max_le_max ?_ h2)
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))

theorem norm_coeff_differenceError_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin j →₀ ℕ) :
    ‖coeff J (differenceError τ π f)‖ ≤ ‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  have hA := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  by_contra hcon
  push_neg at hcon
  have hK : ∀ K, ‖coeff J (differenceError τ π f)‖ ≤ (Desingularization.NonarchimedeanAnalysis.supNorm f * max ‖π‖⁻¹ 1) * ρ ^ K := by
    intro K
    set N := J.degree + K
    have hsplit : f = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f) := by ring
    have e : differenceError τ π f = differenceError τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + differenceError τ π (f - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f) := by
      conv_lhs => rw [hsplit]
      exact differenceError_add τ π hτ hρ0 hρ1 hπ0 hπ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_truncBox hf N) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub_truncBox hf N)
    have hpoly := norm_coeff_differenceError_polynomial_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.truncBox N f) hA
      (fun I => by rw [← MvPolynomial.coeff_coe]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_truncBox_le N f I).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)) J
    have htail := norm_coeff_differenceError_sub_truncation_le τ π hτ hρ0 hρ1 hπ0 hπ1 hd hf J K
    have hmax : ‖coeff J (differenceError τ π f)‖ ≤ max (‖π‖ * Desingularization.NonarchimedeanAnalysis.supNorm f)
        (max (‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1))) (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K)) := by
      rw [e, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hpoly htail)
    have hB : max (‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1))) (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K) ≤ (Desingularization.NonarchimedeanAnalysis.supNorm f * max ‖π‖⁻¹ 1) * ρ ^ K := by
      have hρK : ρ ^ (K + 1) ≤ ρ ^ K := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
      refine max_le ?_ ?_
      · calc ‖π‖⁻¹ * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (K + 1)) ≤ max ‖π‖⁻¹ 1 * (Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K) :=
              mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hρK hA) (by positivity)
                (le_trans zero_le_one (le_max_right _ _))
          _ = _ := by ring
      · calc Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ K = Desingularization.NonarchimedeanAnalysis.supNorm f * 1 * ρ ^ K := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)
              (pow_nonneg hρ0 _)
    rcases le_max_iff.1 hmax with h | h
    · exact absurd h (not_le.2 hcon)
    · exact h.trans hB
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hρ0 hρ1 hK
  rw [this, norm_zero] at hcon
  exact absurd hcon (not_lt.2 (mul_nonneg (norm_nonneg _) hA))

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
