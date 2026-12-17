import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Filtration
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P]

noncomputable def monomialSet (τ : Fin j → GlobalFrames.series j P) (I : Fin j →₀ ℕ) : GlobalFrames.series j P :=
  I.prod fun m e => τ m ^ e

lemma coeff_comp (τ : Fin j → GlobalFrames.series j P) (f : GlobalFrames.series j P) (J : Fin j →₀ ℕ) :
    coeff J (GlobalFrames.comparison τ f) = ∑' I, coeff I f * coeff J (monomialSet τ I) := rfl

def IsAdmissible (ρ : ℝ) (τ : Fin j → GlobalFrames.series j P) : Prop :=
  ∀ m, GlobalFrames.IsIntegral (τ m) ∧ ‖constantCoeff (τ m)‖ ≤ ρ

lemma monomialSum_zero (τ : Fin j → GlobalFrames.series j P) : monomialSet τ 0 = 1 := by simp [monomialSet]

lemma monomialSum_add (τ : Fin j → GlobalFrames.series j P) (I J : Fin j →₀ ℕ) :
    monomialSet τ (I + J) = monomialSet τ I * monomialSet τ J :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

variable [IsUltrametricDist P] {ρ : ℝ} {τ : Fin j → GlobalFrames.series j P}

lemma mem_filtration_one (ρ : ℝ) : filtration ρ 1 0 (1 : GlobalFrames.series j P) :=
  mem_filtration_of_hasBoundedCoeffs fun J => by rw [coeff_one]; split_ifs <;> simp

lemma mem_filtration_tau (hτ : IsAdmissible ρ τ) (m : Fin j) : filtration ρ 1 1 (τ m) := by
  intro J
  by_cases hJ : J = 0
  · subst hJ
    rw [coeff_zero_eq_constantCoeff_apply, map_zero, Nat.sub_zero, pow_one, one_mul]
    exact (hτ m).2
  · have : 1 ≤ J.degree := Nat.one_le_iff_ne_zero.2 (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    rw [show 1 - J.degree = 0 by omega, pow_zero, mul_one]; exact (hτ m).1 J

lemma mem_filtration_monomialSum (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (I : Fin j →₀ ℕ) :
    filtration ρ 1 I.degree (monomialSet τ I) := by
  unfold monomialSet Finsupp.prod
  rw [Finsupp.degree_apply]
  induction I.support using Finset.induction_on with
  | empty => simpa using mem_filtration_one (j := j) (P := P) ρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have h1 := (mem_filtration_tau hτ a).pow hρ0 hρ1 zero_le_one (I a)
    rw [one_pow, one_mul] at h1
    simpa using h1.mul ih hρ0 hρ1 zero_le_one zero_le_one

lemma norm_coeff_monomialSum (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (I J : Fin j →₀ ℕ) :
    ‖coeff J (monomialSet τ I)‖ ≤ ρ ^ (I.degree - J.degree) := by
  simpa using mem_filtration_monomialSum hτ hρ0 hρ1 I J

lemma mem_filtration_comp (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    {g : GlobalFrames.series j P} (hg : filtration ρ C n g) : filtration ρ C n (GlobalFrames.comparison τ g) := fun K => by
  rw [coeff_comp]
  refine norm_tsum_le_of_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  rw [norm_mul]
  calc ‖coeff I g‖ * ‖coeff K (monomialSet τ I)‖
      ≤ (C * ρ ^ (n - I.degree)) * ρ ^ (I.degree - K.degree) :=
        mul_le_mul (hg I) (norm_coeff_monomialSum hτ hρ0 hρ1 I K) (norm_nonneg _)
          (mul_nonneg hC (pow_nonneg hρ0 _))
    _ = C * ρ ^ ((n - I.degree) + (I.degree - K.degree)) := by rw [pow_add]; ring
    _ ≤ C * ρ ^ (n - K.degree) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 (by omega)) hC

lemma hasBoundedCoeffs_comp (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    IsBounded (GlobalFrames.comparison τ f) :=
  ⟨supNorm f, mem_filtration_zero_iff.1 (mem_filtration_comp hτ hρ0 hρ1 (supNorm_nonneg f) (mem_filtration_of_hasBoundedCoeffs (norm_coeff_le_supNorm hf)))⟩

lemma supNorm_comp_le (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f : GlobalFrames.series j P} (hf : IsBounded f) :
    supNorm (GlobalFrames.comparison τ f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg f)
    (mem_filtration_zero_iff.1 (mem_filtration_comp hτ hρ0 hρ1 (supNorm_nonneg f) (mem_filtration_of_hasBoundedCoeffs (norm_coeff_le_supNorm hf))))

lemma summable_comp [CompleteSpace P] (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : GlobalFrames.series j P}
    (hf : IsBounded f) (J : Fin j →₀ ℕ) : Summable fun I => coeff I f * coeff J (monomialSet τ I) := by
  apply summable_of_finite_ge
  intro ε hε
  set C' := supNorm f + 1
  have hC' : 0 < C' := by have := supNorm_nonneg f; positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC') hρ1
  apply (finite_setOf_degree_le (σ := Fin j) (J.degree + N)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq] at hI ⊢
  by_contra hlt
  push Not at hlt
  have : ‖coeff I f * coeff J (monomialSet τ I)‖ < ε := by
    rw [norm_mul]
    calc ‖coeff I f‖ * ‖coeff J (monomialSet τ I)‖ ≤ C' * ρ ^ N := by
          apply mul_le_mul (by linarith [norm_coeff_le_supNorm hf I])
            ((norm_coeff_monomialSum hτ hρ0 hρ1.le I J).trans
              (pow_le_pow_of_le_one hρ0 hρ1.le (by omega))) (norm_nonneg _) hC'.le
      _ < ε := by rwa [lt_div_iff₀' hC'] at hN
  exact absurd hI (not_le.2 this)

lemma comp_add [CompleteSpace P] (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : GlobalFrames.series j P}
    (hf : IsBounded f) (hg : IsBounded g) : GlobalFrames.comparison τ (f + g) = GlobalFrames.comparison τ f + GlobalFrames.comparison τ g := by
  ext J
  rw [map_add, coeff_comp, coeff_comp, coeff_comp]
  simp only [map_add, add_mul]
  exact (summable_comp hτ hρ0 hρ1 hf J).tsum_add (summable_comp hτ hρ0 hρ1 hg J)

lemma comp_C_mul (a : P) (f : GlobalFrames.series j P) : GlobalFrames.comparison τ (C a * f) = C a * GlobalFrames.comparison τ f := by
  ext J
  rw [coeff_C_mul, coeff_comp, coeff_comp, ← tsum_mul_left]
  congr 1; ext I; rw [coeff_C_mul, mul_assoc]

lemma comp_coe (τ : Fin j → GlobalFrames.series j P) (p : MvPolynomial (Fin j) P) :
    GlobalFrames.comparison τ (p : GlobalFrames.series j P) = MvPolynomial.aeval τ p := by
  ext J
  rw [coeff_comp, tsum_eq_sum (s := p.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, coeff_C_mul]
  rfl

lemma comp_one (τ : Fin j → GlobalFrames.series j P) : GlobalFrames.comparison τ 1 = 1 := by
  simpa using comp_coe τ 1

lemma comp_C (τ : Fin j → GlobalFrames.series j P) (a : P) : GlobalFrames.comparison τ (C a) = C a := by
  have := comp_coe τ (MvPolynomial.C a)
  rw [MvPolynomial.coe_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

lemma comp_X (τ : Fin j → GlobalFrames.series j P) (m : Fin j) : GlobalFrames.comparison τ (X m) = τ m := by
  have := comp_coe τ (MvPolynomial.X m)
  rwa [MvPolynomial.coe_X, MvPolynomial.aeval_X] at this

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
