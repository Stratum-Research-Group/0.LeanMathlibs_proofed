import Desingularization.CompleteValuedFields.CoeffBoundedPow

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P]

noncomputable def monomialSubst (τ : Fin j → Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : Polydisc.PolydiscSeries j P :=
  I.prod fun m e => τ m ^ e

lemma coeff_comp (τ : Fin j → Polydisc.PolydiscSeries j P) (f : Polydisc.PolydiscSeries j P) (J : Fin j →₀ ℕ) :
    coeff J (Polydisc.comp τ f) = ∑' I, coeff I f * coeff J (monomialSubst τ I) := rfl

def IsAdmissibleSubst (ρ : ℝ) (τ : Fin j → Polydisc.PolydiscSeries j P) : Prop :=
  ∀ m, Polydisc.HasIntegralCoeffs (τ m) ∧ ‖constantCoeff (τ m)‖ ≤ ρ

lemma monomialSubst_zero (τ : Fin j → Polydisc.PolydiscSeries j P) : monomialSubst τ 0 = 1 := by simp [monomialSubst]

lemma monomialSubst_add (τ : Fin j → Polydisc.PolydiscSeries j P) (I J : Fin j →₀ ℕ) :
    monomialSubst τ (I + J) = monomialSubst τ I * monomialSubst τ J :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

variable [IsUltrametricDist P] {ρ : ℝ} {τ : Fin j → Polydisc.PolydiscSeries j P}

lemma isCoeffBoundedPow_one (ρ : ℝ) : IsCoeffBoundedPow ρ 1 0 (1 : Polydisc.PolydiscSeries j P) :=
  isCoeffBoundedPow_exponent_zero_of_norm_coeff_le fun J => by rw [coeff_one]; split_ifs <;> simp

lemma isCoeffBoundedPow_of_isAdmissibleSubst (hτ : IsAdmissibleSubst ρ τ) (m : Fin j) : IsCoeffBoundedPow ρ 1 1 (τ m) := by
  intro J
  by_cases hJ : J = 0
  · subst hJ
    rw [coeff_zero_eq_constantCoeff_apply, map_zero, Nat.sub_zero, pow_one, one_mul]
    exact (hτ m).2
  · have : 1 ≤ J.degree := Nat.one_le_iff_ne_zero.2 (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one]
    exact (hτ m).1 J

lemma isCoeffBoundedPow_monomialSubst (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (I : Fin j →₀ ℕ) :
    IsCoeffBoundedPow ρ 1 I.degree (monomialSubst τ I) := by
  unfold monomialSubst Finsupp.prod
  rw [Finsupp.degree_apply]
  induction I.support using Finset.induction_on with
  | empty => simpa using isCoeffBoundedPow_one (j := j) (P := P) ρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := (isCoeffBoundedPow_of_isAdmissibleSubst hτ a).pow hρ0 hρ1 zero_le_one (I a)
    rw [one_pow, one_mul] at h1
    simpa using h1.mul ih hρ0 hρ1 zero_le_one zero_le_one

lemma norm_coeff_monomialSubst_le (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (I J : Fin j →₀ ℕ) :
    ‖coeff J (monomialSubst τ I)‖ ≤ ρ ^ (I.degree - J.degree) := by
  simpa using isCoeffBoundedPow_monomialSubst hτ hρ0 hρ1 I J

lemma isCoeffBoundedPow_comp (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    {g : Polydisc.PolydiscSeries j P} (hg : IsCoeffBoundedPow ρ C n g) : IsCoeffBoundedPow ρ C n (Polydisc.comp τ g) := fun K => by
  rw [coeff_comp]
  refine norm_tsum_le_of_forall_norm_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  rw [norm_mul]
  calc ‖coeff I g‖ * ‖coeff K (monomialSubst τ I)‖
      ≤ (C * ρ ^ (n - I.degree)) * ρ ^ (I.degree - K.degree) :=
        mul_le_mul (hg I) (norm_coeff_monomialSubst_le hτ hρ0 hρ1 I K) (norm_nonneg _)
          (mul_nonneg hC (pow_nonneg hρ0 _))
    _ = C * ρ ^ ((n - I.degree) + (I.degree - K.degree)) := by rw [pow_add]; ring
    _ ≤ C * ρ ^ (n - K.degree) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hC

lemma hasBoundedCoeffs_comp (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    HasBoundedCoeffs (Polydisc.comp τ f) :=
  ⟨supNorm f, isCoeffBoundedPow_exponent_zero_iff.1 (isCoeffBoundedPow_comp hτ hρ0 hρ1 (supNorm_nonneg f) (isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (norm_coeff_le_supNorm hf)))⟩

lemma supNorm_comp_le (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    supNorm (Polydisc.comp τ f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg f)
    (isCoeffBoundedPow_exponent_zero_iff.1 (isCoeffBoundedPow_comp hτ hρ0 hρ1 (supNorm_nonneg f) (isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (norm_coeff_le_supNorm hf))))

lemma summable_coeff_mul_coeff_monomialSubst [CompleteSpace P] (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : Polydisc.PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) (J : Fin j →₀ ℕ) : Summable fun I => coeff I f * coeff J (monomialSubst τ I) := by
  apply summable_of_finite_setOf_le_norm
  intro ε hε
  set C' := supNorm f + 1
  have hC' : 0 < C' := by have := supNorm_nonneg f; positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC') hρ1
  apply (finite_setOf_degree_le (σ := Fin j) (J.degree + N)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  by_contra hlt
  push Not at hlt
  have : ‖coeff I f * coeff J (monomialSubst τ I)‖ < ε := by
    rw [norm_mul]
    calc ‖coeff I f‖ * ‖coeff J (monomialSubst τ I)‖ ≤ C' * ρ ^ N := by
          apply mul_le_mul (by linarith [norm_coeff_le_supNorm hf I])
            ((norm_coeff_monomialSubst_le hτ hρ0 hρ1.le I J).trans
              (pow_le_pow_of_le_one hρ0 hρ1.le (by omega))) (norm_nonneg _) hC'.le
      _ < ε := by rwa [lt_div_iff₀' hC'] at hN
  exact absurd hI (not_le.2 this)

lemma comp_add [CompleteSpace P] (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : Polydisc.PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) : Polydisc.comp τ (f + g) = Polydisc.comp τ f + Polydisc.comp τ g := by
  ext J
  rw [map_add, coeff_comp, coeff_comp, coeff_comp]
  simp only [map_add, add_mul]
  exact (summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hf J).tsum_add (summable_coeff_mul_coeff_monomialSubst hτ hρ0 hρ1 hg J)

lemma comp_C_mul (a : P) (f : Polydisc.PolydiscSeries j P) : Polydisc.comp τ (C a * f) = C a * Polydisc.comp τ f := by
  ext J
  rw [coeff_C_mul, coeff_comp, coeff_comp, ← tsum_mul_left]
  congr 1
  ext I
  rw [coeff_C_mul, mul_assoc]

lemma comp_coe (τ : Fin j → Polydisc.PolydiscSeries j P) (p : MvPolynomial (Fin j) P) :
    Polydisc.comp τ (p : Polydisc.PolydiscSeries j P) = MvPolynomial.aeval τ p := by
  ext J
  rw [coeff_comp, tsum_eq_sum (s := p.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_C_mul]
  rfl

lemma comp_one (τ : Fin j → Polydisc.PolydiscSeries j P) : Polydisc.comp τ 1 = 1 := by
  simpa using comp_coe τ 1

lemma comp_C (τ : Fin j → Polydisc.PolydiscSeries j P) (a : P) : Polydisc.comp τ (C a) = C a := by
  have := comp_coe τ (MvPolynomial.C a)
  rw [MvPolynomial.coe_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

lemma comp_X (τ : Fin j → Polydisc.PolydiscSeries j P) (m : Fin j) : Polydisc.comp τ (X m) = τ m := by
  have := comp_coe τ (MvPolynomial.X m)
  rwa [MvPolynomial.coe_X, MvPolynomial.aeval_X] at this

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
