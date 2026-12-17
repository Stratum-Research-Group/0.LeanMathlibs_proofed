import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.RestrictedEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_monomial {τ : Fin m → GlobalFrames.series m P} (hτ : ∀ l, IntegralityCondition (τ l)) (I : Fin m →₀ ℕ) :
    IntegralityCondition (monomialSet τ I) := hasIntegralCoeffs_prod _ _ (fun x => hasIntegralCoeffs_pow (hτ x) _)

lemma norm_coeff_comp_le {τ : Fin m → GlobalFrames.series m P} (hτ : ∀ l, IntegralityCondition (τ l)) {f : GlobalFrames.series m P}
    (hf : IsBounded f) (J : Fin m →₀ ℕ) : ‖coeff J (GlobalFrames.comparison τ f)‖ ≤ supNorm f := by
  rw [coeff_comp]
  refine norm_tsum_le_of_le (supNorm_nonneg _) fun I => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hasIntegralCoeffs_monomial hτ I J)).trans (norm_coeff_le_supNorm hf I)

lemma supNorm_comp_le {τ : Fin m → GlobalFrames.series m P} (hτ : ∀ l, IntegralityCondition (τ l)) {f : GlobalFrames.series m P}
    (hf : IsBounded f) : supNorm (GlobalFrames.comparison τ f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg _) (norm_coeff_comp_le hτ hf)

lemma comp_zero (τ : Fin m → GlobalFrames.series m P) : GlobalFrames.comparison τ 0 = 0 := by
  ext J
  simp [coeff_comp]

lemma isRestricted_aeval {τ : Fin m → GlobalFrames.series m P} (hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (τ l)) (p : MvPolynomial (Fin m) P) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (MvPolynomial.aeval τ p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    exact (restrict (Fin m) P).algebraMap_mem a
  | add p q hp hq =>
    rw [map_add]
    exact isRestricted_add hp hq
  | mul_X p l hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact isRestricted_mul hp (hτR l)

lemma constantCoeff_monomial (τ : Fin m → GlobalFrames.series m P) (I : Fin m →₀ ℕ) :
    constantCoeff (monomialSet τ I) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun l => constantCoeff (τ l)) I := by
  unfold monomialSet Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
  rw [map_prod]
  simp [map_pow]

lemma constantCoeff_comp (τ : Fin m → GlobalFrames.series m P) (f : GlobalFrames.series m P) :
    constantCoeff (GlobalFrames.comparison τ f) = evalAt (fun l => constantCoeff (τ l)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, eval_eq_tsum]
  congr 1
  ext I
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_monomial]

variable [CompleteSpace P]

lemma summable_comp {τ : Fin m → GlobalFrames.series m P} (hτ : ∀ l, IntegralityCondition (τ l)) {f : GlobalFrames.series m P}
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (J : Fin m →₀ ℕ) : Summable fun I => coeff I f * coeff J (monomialSet τ I) :=
  summable_of_finite_ge fun ε hε => (hf ε hε).subset fun I hI => by
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [norm_mul] at hI
    exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (hasIntegralCoeffs_monomial hτ I J))

lemma comp_add {τ : Fin m → GlobalFrames.series m P} (hτ : ∀ l, IntegralityCondition (τ l)) {f g : GlobalFrames.series m P}
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) : GlobalFrames.comparison τ (f + g) = GlobalFrames.comparison τ f + GlobalFrames.comparison τ g := by
  ext J
  simp only [coeff_comp, map_add, add_mul]
  exact (summable_comp hτ hf J).tsum_add (summable_comp hτ hg J)

lemma isRestricted_comp {τ : Fin m → GlobalFrames.series m P} (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (τ l))
    {f : GlobalFrames.series m P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (GlobalFrames.comparison τ f) := by
  intro ε hε
  obtain ⟨p₀, hp, -⟩ := exists_polynomial_approx hf (half_pos hε)
  have hpr := isRestricted_coe (σ := Fin m) p₀
  have hc := comp_coe τ p₀
  set p : GlobalFrames.series m P := (p₀ : GlobalFrames.series m P)
  have hfp : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f - p) := isRestricted_sub hf hpr
  have e : GlobalFrames.comparison τ f = GlobalFrames.comparison τ (f - p) + MvPolynomial.aeval τ p₀ := by
    rw [← hc, ← comp_add hτ hfp hpr, sub_add_cancel]
  refine (isRestricted_aeval hτR p₀ ε hε).subset fun J hJ => ?_
  simp only [Set.mem_ofPred_eq] at hJ ⊢
  rw [e, map_add] at hJ
  have h1 : ‖coeff J (GlobalFrames.comparison τ (f - p))‖ ≤ ε / 2 :=
    (norm_coeff_comp_le hτ (IsRestricted.hasBoundedCoeffs hfp) J).trans (supNorm_le_of_lt (half_pos hε) hp)
  have h2 := IsUltrametricDist.norm_add_le_max (coeff J (GlobalFrames.comparison τ (f - p)))
    (coeff J (MvPolynomial.aeval τ p₀))
  by_contra h
  push Not at h
  have := lt_of_le_of_lt h2 (max_lt (by linarith) h)
  linarith

lemma comp_mul {τ : Fin m → GlobalFrames.series m P} (hτ : ∀ l, IntegralityCondition (τ l)) {f g : GlobalFrames.series m P}
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) : GlobalFrames.comparison τ (f * g) = GlobalFrames.comparison τ f * GlobalFrames.comparison τ g :=
  mul_eq_of_dense (GlobalFrames.comparison τ) (fun f g hf hg => comp_add hτ hf hg)
    (fun p q => by rw [← MvPolynomial.coe_mul, comp_coe, comp_coe, comp_coe, map_mul])
    (fun f hf J => norm_coeff_comp_le hτ (IsRestricted.hasBoundedCoeffs hf) J) hf hg

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def shift (b : Fin m → P) : Fin m → GlobalFrames.series m P := fun l => C (b l) + X l

lemma hasIntegralCoeffs_shift {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (l : Fin m) : IntegralityCondition (shift b l) := by
  classical
  intro I
  simp only [shift, map_add, coeff_C, coeff_X]
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) (Finsupp.single_ne_zero.2 one_ne_zero).symm
  · simpa using hb l
  · simp
  · simp

lemma isRestricted_shift (b : Fin m → P) (l : Fin m) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (shift b l) :=
  isRestricted_add (isRestricted_C _) (isRestricted_X _)

lemma constantCoeff_shift (b : Fin m → P) : (fun l => constantCoeff (shift b l)) = b := by
  funext l
  simp [shift]

lemma constantCoeff_comp_shift (b : Fin m → P) (f : GlobalFrames.series m P) :
    constantCoeff (GlobalFrames.comparison (shift b) f) = evalAt b f := by
  rw [constantCoeff_comp, constantCoeff_shift]

lemma constantCoeff_aeval_shift (b : Fin m → P) (p : MvPolynomial (Fin m) P) :
    constantCoeff (MvPolynomial.aeval (shift b) p) = MvPolynomial.eval b p := by
  rw [← comp_coe, constantCoeff_comp_shift, evalAt_coe]

lemma coeff_one_aeval_shift (b : Fin m → P) (k : Fin m) (p : MvPolynomial (Fin m) P) :
    coeff (Finsupp.single k 1) (MvPolynomial.aeval (shift b) p) =
      MvPolynomial.eval b (MvPolynomial.pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), MvPolynomial.pderiv_C,
      map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p l hp =>
    rw [map_mul (MvPolynomial.aeval (shift b)) p (MvPolynomial.X l), MvPolynomial.aeval_X,
      Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add,
      map_mul (MvPolynomial.eval b), map_mul (MvPolynomial.eval b), MvPolynomial.eval_X, ← hp]
    simp only [shift, mul_add, map_add, coeff_mul_C]
    rw [show (X l : GlobalFrames.series m P) = MvPowerSeries.monomial (Finsupp.single l 1) 1 from rfl, coeff_mul_monomial]
    by_cases hl : l = k
    · subst hl
      rw [if_pos le_rfl, tsub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_shift,
        Pi.single_eq_same, map_one]
      ring
    · rw [if_neg, Pi.single_eq_of_ne hl, map_zero]
      · ring
      · intro h
        have := h l
        simp [Finsupp.single_apply, hl] at this

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints
