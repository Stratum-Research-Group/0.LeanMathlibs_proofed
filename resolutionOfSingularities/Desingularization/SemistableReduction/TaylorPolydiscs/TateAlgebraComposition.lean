import Desingularization.SemistableReduction.TaylorPolydiscs.TateAlgebraEvaluation
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffsNormLeOne_monomialSeries {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffsNormLeOne (τ l)) (I : Fin m →₀ ℕ) :
    CoeffsNormLeOne (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) := coeffsNormLeOne_prod _ _ (fun x => coeffsNormLeOne_pow (hτ x) _)

lemma norm_coeff_comp_le_supNorm {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffsNormLeOne (τ l)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin m →₀ ℕ) : ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeffsNormLeOne_monomialSeries hτ I J)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I)

lemma supNorm_comp_le {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffsNormLeOne (τ l)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_coeff_comp_le_supNorm hτ hf)

lemma comp_zero (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ 0 = 0 := by
  ext J; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]

lemma isRestricted_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    (p : MvPolynomial (Fin m) P) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval τ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact (tateAlgebra (Fin m) P).algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact isRestricted_add hp hq
  | mul_X p l hp => rw [map_mul, MvPolynomial.aeval_X]; exact isRestricted_mul hp (hτR l)

lemma constantCoeff_monomialSeries (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (I : Fin m →₀ ℕ) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => constantCoeff (τ l)) I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod; rw [map_prod]; simp [map_pow]

lemma constantCoeff_comp (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => constantCoeff (τ l)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; ext I; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_monomialSeries]

variable [CompleteSpace P]

lemma summable_coeff_mul_coeff_monomialSeries {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffsNormLeOne (τ l)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (J : Fin m →₀ ℕ) : Summable fun I => coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (hf ε hε).subset fun I hI => by
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [norm_mul] at hI
    exact hI.trans (mul_le_of_le_one_right (norm_nonneg _) (coeffsNormLeOne_monomialSeries hτ I J))

lemma comp_add {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffsNormLeOne (τ l)) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f + g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  ext J
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, map_add, add_mul]
  exact (summable_coeff_mul_coeff_monomialSeries hτ hf J).tsum_add (summable_coeff_mul_coeff_monomialSeries hτ hg J)

lemma isRestricted_comp {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffsNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := by
  intro ε hε
  obtain ⟨p₀, hp, -⟩ := exists_mvPolynomial_approx hf (half_pos hε)
  have hpr := isRestricted_coe (σ := Fin m) p₀
  have hc := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe τ p₀
  set p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := (p₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  have hfp : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - p) := isRestricted_sub hf hpr
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - p) + MvPolynomial.aeval τ p₀ := by
    rw [← hc, ← comp_add hτ hfp hpr, sub_add_cancel]
  refine (isRestricted_aeval hτR p₀ ε hε).subset fun J hJ => ?_
  simp only [Set.mem_ofPred_eq] at hJ ⊢
  rw [e, map_add] at hJ
  have h1 : ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - p))‖ ≤ ε / 2 :=
    (norm_coeff_comp_le_supNorm hτ (IsRestricted.isBounded hfp) J).trans (supNorm_le_of_forall_norm_coeff_lt (half_pos hε) hp)
  have h2 := IsUltrametricDist.norm_add_le_max (coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - p)))
    (coeff J (MvPolynomial.aeval τ p₀))
  by_contra h
  push Not at h
  have := lt_of_le_of_lt h2 (max_lt (by linarith) h)
  linarith

lemma comp_mul {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hτ : ∀ l, CoeffsNormLeOne (τ l)) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f * g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f * Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g :=
  map_mul_of_map_mul_mvPolynomial (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ) (fun f g hf hg => comp_add hτ hf hg)
    (fun p q => by rw [← MvPolynomial.coe_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, map_mul])
    (fun f hf J => norm_coeff_comp_le_supNorm hτ (IsRestricted.isBounded hf) J) hf hg

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def translate (b : Fin m → P) : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun l => C (b l) + X l

lemma coeffsNormLeOne_translate {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (l : Fin m) : CoeffsNormLeOne (translate b l) := by
  classical
  intro I
  simp only [translate, map_add, coeff_C, coeff_X]
  split_ifs with h1 h2 h2
  · exact absurd (h1.symm.trans h2) (Finsupp.single_ne_zero.2 one_ne_zero).symm
  · simpa using hb l
  · simp
  · simp

lemma isRestricted_translate (b : Fin m → P) (l : Fin m) : Desingularization.NonarchimedeanAnalysis.IsRestricted (translate b l) :=
  isRestricted_add (isRestricted_C _) (isRestricted_X _)

lemma constantCoeff_translate (b : Fin m → P) : (fun l => constantCoeff (translate b l)) = b := by
  funext l; simp [translate]

lemma constantCoeff_comp_translate (b : Fin m → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) f) = Desingularization.NonarchimedeanAnalysis.evalTsum b f := by
  rw [constantCoeff_comp, constantCoeff_translate]

lemma constantCoeff_aeval_translate (b : Fin m → P) (p : MvPolynomial (Fin m) P) :
    constantCoeff (MvPolynomial.aeval (translate b) p) = MvPolynomial.eval b p := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, constantCoeff_comp_translate, evalAt_coe]

lemma coeff_single_one_aeval_translate (b : Fin m → P) (k : Fin m) (p : MvPolynomial (Fin m) P) :
    coeff (Finsupp.single k 1) (MvPolynomial.aeval (translate b) p) =
      MvPolynomial.eval b (MvPolynomial.pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero),
      MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p l hp =>
    rw [map_mul (MvPolynomial.aeval (translate b)) p (MvPolynomial.X l), MvPolynomial.aeval_X,
      Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add,
      map_mul (MvPolynomial.eval b), map_mul (MvPolynomial.eval b), MvPolynomial.eval_X, ← hp]
    simp only [translate, mul_add, map_add, coeff_mul_C]
    rw [show (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = monomial (Finsupp.single l 1) 1 from rfl, coeff_mul_monomial]
    by_cases hl : l = k
    · subst hl
      rw [if_pos le_rfl, tsub_self, coeff_zero_eq_constantCoeff_apply, constantCoeff_aeval_translate,
        Pi.single_eq_same, map_one]
      ring
    · rw [if_neg, Pi.single_eq_of_ne hl, map_zero]
      · ring
      · intro h; have := h l; simp [Finsupp.single_apply, hl] at this

end

end Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation
