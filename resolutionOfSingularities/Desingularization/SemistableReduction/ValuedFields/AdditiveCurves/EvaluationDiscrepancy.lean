import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SecondOrderPerturbation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → GlobalFrames.series j P) (π : P)

noncomputable def discrepancyFunction (f : GlobalFrames.series j P) : GlobalFrames.series j P := C π⁻¹ * (GlobalFrames.comparison τ f - f)

noncomputable def errorFunction (f : GlobalFrames.series j P) : GlobalFrames.series j P := discrepancyFunction τ π f - difference τ π f

lemma monomial_X_eq (I : Fin j →₀ ℕ) :
    SeriesComposition.monomialSet (fun m => (X m : GlobalFrames.series j P)) I = ((MvPolynomial.monomial I (1 : P) : MvPolynomial (Fin j) P) : GlobalFrames.series j P) := by
  have h := comp_coe (fun m => (X m : GlobalFrames.series j P)) (MvPolynomial.monomial I (1 : P))
  rw [comp_X_eq_self, MvPolynomial.aeval_monomial, (algebraMap P (GlobalFrames.series j P)).map_one, one_mul] at h
  rw [h]; rfl

lemma comp_monomial_X (I : Fin j →₀ ℕ) :
    GlobalFrames.comparison τ (SeriesComposition.monomialSet (fun m => (X m : GlobalFrames.series j P)) I) = SeriesComposition.monomialSet τ I := by
  rw [monomial_X_eq, comp_coe, MvPolynomial.aeval_monomial, (algebraMap P (GlobalFrames.series j P)).map_one, one_mul]
  rfl

variable {ρ : ℝ} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_evalFun_mono (I J : Fin j →₀ ℕ) :
    ‖coeff J (errorFunction τ π (SeriesComposition.monomialSet (fun m => X m) I))‖ ≤ ‖π‖ := by
  obtain ⟨-, -, R, hR, hRe⟩ := isSecondOrderPerturbation_monomial τ π hπ0 hπ1 (fun m => (hτ m).1) hd I
  have hE : errorFunction τ π (SeriesComposition.monomialSet (fun m => X m) I) = C π * R := by
    unfold errorFunction discrepancyFunction
    rw [comp_monomial_X, hRe]
    have e : C π⁻¹ * (SeriesComposition.monomialSet (fun m => (X m : GlobalFrames.series j P)) I + C π * difference τ π (SeriesComposition.monomialSet (fun m => X m) I) +
        C (π ^ 2) * R - SeriesComposition.monomialSet (fun m => X m) I) =
        C (π⁻¹ * π) * difference τ π (SeriesComposition.monomialSet (fun m => X m) I) + C (π⁻¹ * π ^ 2) * R := by
      simp only [map_mul]; ring
    rw [e, inv_mul_cancel₀ hπ0, map_one, one_mul, pow_two, ← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
    ring
  rw [hE, coeff_C_mul, norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (hR J) (norm_nonneg _)) (by rw [mul_one])

omit hd in
lemma differenceFun_add {f g : GlobalFrames.series j P} (hf : IsBounded f) (hg : IsBounded g) :
    discrepancyFunction τ π (f + g) = discrepancyFunction τ π f + discrepancyFunction τ π g := by
  unfold discrepancyFunction; rw [comp_add hτ hρ0 hρ1 hf hg]; ring

omit hd in
lemma evalFun_add {f g : GlobalFrames.series j P} (hf : IsBounded f) (hg : IsBounded g) :
    errorFunction τ π (f + g) = errorFunction τ π f + errorFunction τ π g := by
  unfold errorFunction; rw [differenceFun_add τ π hτ hρ0 hρ1 hπ0 hπ1 hf hg, map_add]; ring

omit hτ hρ0 hρ1 hπ0 hπ1 hd in
lemma evalFun_C_mul (a : P) (f : GlobalFrames.series j P) : errorFunction τ π (C a * f) = C a * errorFunction τ π f := by
  unfold errorFunction discrepancyFunction
  rw [comp_C_mul, Derivation.leibniz, delta_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]; ring

lemma norm_evalFun_poly (q : MvPolynomial (Fin j) P) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ I, ‖MvPolynomial.coeff I q‖ ≤ M) (J : Fin j →₀ ℕ) :
    ‖coeff J (errorFunction τ π (q : GlobalFrames.series j P))‖ ≤ ‖π‖ * M := by
  classical
  have hq' : (q : GlobalFrames.series j P) = ∑ I ∈ q.support, C (MvPolynomial.coeff I q) *
      SeriesComposition.monomialSet (fun m => (X m : GlobalFrames.series j P)) I := by
    conv_lhs => rw [q.as_sum]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, monomial_X_eq, ← MvPolynomial.coe_C,
      ← MvPolynomial.coe_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hb : ∀ I, IsBounded (C (MvPolynomial.coeff I q) * SeriesComposition.monomialSet (fun m => (X m : GlobalFrames.series j P)) I) :=
    fun I => hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (by rw [monomial_X_eq]; exact ⟨1, fun K => by
      rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial]; split_ifs <;> simp⟩)
  have hsum : ∀ s : Finset (Fin j →₀ ℕ), errorFunction τ π (∑ I ∈ s, C (MvPolynomial.coeff I q) *
      SeriesComposition.monomialSet (fun m => (X m : GlobalFrames.series j P)) I) =
      ∑ I ∈ s, C (MvPolynomial.coeff I q) * errorFunction τ π (SeriesComposition.monomialSet (fun m => X m) I) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [errorFunction, discrepancyFunction, comp_zero]
    | insert b s hbs ih =>
      rw [Finset.sum_insert hbs, Finset.sum_insert hbs, evalFun_add τ π hτ hρ0 hρ1 hπ0 hπ1 (hb b)
        (hasBoundedCoeffs_sum _ _ fun I _ => hb I), ih, evalFun_C_mul]
  rw [hq', hsum]
  refine norm_coeff_sum_le _ _ (mul_nonneg (norm_nonneg _) hM) (fun I _ K => ?_) J
  rw [coeff_C_mul, norm_mul, mul_comm]
  exact mul_le_mul (norm_evalFun_mono τ π hτ hρ0 hρ1 hπ0 hπ1 hd I K) (hq I) (norm_nonneg _) (norm_nonneg _)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  (τ : Fin j → GlobalFrames.series j P) (π : P)
variable {ρ : ℝ} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hπ0 : π ≠ 0) (hπ1 : ‖π‖ ≤ 1)
  (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖)
include hτ hρ0 hρ1 hπ0 hπ1 hd

lemma norm_evalFun_tail {f : GlobalFrames.series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) (K : ℕ) :
    ‖coeff J (errorFunction τ π (f - truncate (J.degree + K) f))‖ ≤
      max (‖π‖⁻¹ * (supNorm f * ρ ^ (K + 1))) (supNorm f * ρ ^ K) := by
  classical
  set N := J.degree + K
  set t : GlobalFrames.series j P := f - truncate N f
  have hA := supNorm_nonneg f
  have hb : ∀ I, ‖coeff I t‖ ≤ supNorm f := fun I => (norm_coeff_sub_trunc_le N f I).trans (norm_coeff_le_supNorm hf I)
  have hFt : filtration ρ (supNorm f) (N + 1) t := mem_filtration_of_support hb (support_sub_trunc N f) hρ0
  have hJt : coeff J t = 0 := support_sub_trunc N f J (by omega)
  have h1 : ‖coeff J (GlobalFrames.comparison τ t)‖ ≤ supNorm f * ρ ^ (K + 1) := by
    have h := mem_filtration_comp hτ hρ0 hρ1.le hA hFt J
    rwa [show N + 1 - J.degree = K + 1 by omega] at h
  have h2 : ‖coeff J (difference τ π t)‖ ≤ supNorm f * ρ ^ K := by
    rw [delta_apply, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA (pow_nonneg hρ0 _))
      (fun c _ => ?_)
    have hc : filtration ρ 1 0 (coefficientVector τ π c) := mem_filtration_of_hasBoundedCoeffs (isIntegral_constVec τ π hπ0 (fun m => (hτ m).1) hd c)
    have hp : filtration ρ (supNorm f) N (MvPowerSeries.pderiv (R := P) c t) := by
      rw [← pderiv_eq]; exact filtration.pderiv (by simpa using hFt) c
    have h := (hc.mul hp hρ0 hρ1.le zero_le_one hA) J
    rw [one_mul, zero_add, show N - J.degree = K by omega] at h
    exact h
  unfold errorFunction discrepancyFunction
  rw [map_sub, coeff_C_mul, map_sub, hJt, sub_zero]
  refine le_trans (norm_sub_le_max _ _) (max_le_max ?_ h2)
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (norm_nonneg _))

theorem norm_evalFun_le {f : GlobalFrames.series j P} (hf : IsBounded f) (J : Fin j →₀ ℕ) :
    ‖coeff J (errorFunction τ π f)‖ ≤ ‖π‖ * supNorm f := by
  classical
  have hA := supNorm_nonneg f
  by_contra hcon
  push_neg at hcon
  have hK : ∀ K, ‖coeff J (errorFunction τ π f)‖ ≤ (supNorm f * max ‖π‖⁻¹ 1) * ρ ^ K := by
    intro K
    set N := J.degree + K
    have hsplit : f = (truncate N f : GlobalFrames.series j P) + (f - truncate N f) := by ring
    have e : errorFunction τ π f = errorFunction τ π (truncate N f : GlobalFrames.series j P) + errorFunction τ π (f - truncate N f) := by
      conv_lhs => rw [hsplit]
      exact evalFun_add τ π hτ hρ0 hρ1 hπ0 hπ1 (isBounded_trunc hf N) (hasBoundedCoeffs_sub_truncate hf N)
    have hpoly := norm_evalFun_poly τ π hτ hρ0 hρ1 hπ0 hπ1 hd (truncate N f) hA
      (fun I => by rw [← MvPolynomial.coeff_coe]; exact (norm_coeff_trunc_le N f I).trans (norm_coeff_le_supNorm hf I)) J
    have htail := norm_evalFun_tail τ π hτ hρ0 hρ1 hπ0 hπ1 hd hf J K
    have hmax : ‖coeff J (errorFunction τ π f)‖ ≤ max (‖π‖ * supNorm f)
        (max (‖π‖⁻¹ * (supNorm f * ρ ^ (K + 1))) (supNorm f * ρ ^ K)) := by
      rw [e, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hpoly htail)
    have hB : max (‖π‖⁻¹ * (supNorm f * ρ ^ (K + 1))) (supNorm f * ρ ^ K) ≤ (supNorm f * max ‖π‖⁻¹ 1) * ρ ^ K := by
      have hρK : ρ ^ (K + 1) ≤ ρ ^ K := pow_le_pow_of_le_one hρ0 hρ1.le (by omega)
      refine max_le ?_ ?_
      · calc ‖π‖⁻¹ * (supNorm f * ρ ^ (K + 1)) ≤ max ‖π‖⁻¹ 1 * (supNorm f * ρ ^ K) :=
              mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left hρK hA) (by positivity)
                (le_trans zero_le_one (le_max_right _ _))
          _ = _ := by ring
      · calc supNorm f * ρ ^ K = supNorm f * 1 * ρ ^ K := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hA)
              (pow_nonneg hρ0 _)
    rcases le_max_iff.1 hmax with h | h
    · exact absurd h (not_le.2 hcon)
    · exact h.trans hB
  have h0 := eq_zero_of_norm_le_pow hρ0 hρ1 hK
  rw [h0, norm_zero] at hcon
  exact absurd hcon (not_lt.2 (mul_nonneg (norm_nonneg _) hA))

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
