import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma monomialEval_const_mul (t : Q) (u : σ → Q) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => t * u m) I = t ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

lemma lt_norm_add_of_lt_norm_of_norm_le {x y : Q} {ρ : ℝ} (hx : ρ < ‖x‖) (hy : ‖y‖ ≤ ρ) : ρ < ‖x + y‖ := by
  by_contra h
  push Not at h
  have hm : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
    have := IsUltrametricDist.norm_add_le_max (x + y) (-y)
    simpa using this
  have h2 := lt_of_lt_of_le hx hm
  rcases le_total ‖x + y‖ ‖y‖ with hh | hh
  · rw [max_eq_right hh] at h2; linarith
  · rw [max_eq_left hh] at h2; linarith

lemma exists_pos_lt_one_lt_mul_pow {c ρ : ℝ} (d : ℕ) (h : ρ < c) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ρ < c * r ^ d := by
  have ht : Tendsto (fun r : ℝ => c * r ^ d) (𝓝 1) (𝓝 (c * 1 ^ d)) :=
    ((continuous_const.mul (continuous_pow d)).tendsto 1)
  rw [one_pow, mul_one] at ht
  have ev := ht.eventually (lt_mem_nhds h)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨max (1 / 2) (1 - ε / 2), by positivity, max_lt (by norm_num) (by linarith), hε' ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := le_max_right (1 / 2 : ℝ) (1 - ε / 2); linarith
  · have := max_lt (show (1 / 2 : ℝ) < 1 by norm_num) (show 1 - ε / 2 < 1 by linarith); linarith

variable [CompleteSpace Q]

lemma exists_lt_norm_evalTsum_of_pos_of_lt_supNorm [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < Desingularization.NonarchimedeanAnalysis.supNorm f) : ∃ z : σ → Q, (∀ m, ‖z m‖ < 1) ∧ ρ < ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ := by
  classical
  obtain ⟨I₀, hI₀⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hf hρ
  obtain ⟨r, hr0, hr1, hr⟩ := exists_pos_lt_one_lt_mul_pow I₀.degree hI₀
  obtain ⟨t, ht⟩ := hon r hr0.le
  set a : (σ →₀ ℕ) → Q := fun I => coeff I f * t ^ I.degree with ha
  have hna : ∀ I, ‖a I‖ = ‖coeff I f‖ * r ^ I.degree := fun I => by
    simp [ha, norm_mul, norm_pow, ht]
  have hab : ∀ I, ‖a I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * r ^ I.degree := fun I => by
    rw [hna]; exact mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I) (pow_nonneg hr0.le _)
  have hSf : {I | ρ ≤ ‖a I‖}.Finite := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_le_norm_of_norm_le_geometric hr0.le hr1 hab ρ hρ0
  set S := hSf.toFinset with hS
  have hmemS : ∀ I, I ∈ S ↔ ρ ≤ ‖a I‖ := fun I => by simp [hS]
  have hI₀S : I₀ ∈ S := (hmemS I₀).2 (by rw [hna]; exact hr.le)
  obtain ⟨I₁, hI₁S, hI₁⟩ := S.exists_max_image (fun I => ‖a I‖) ⟨I₀, hI₀S⟩
  have hM : ρ < ‖a I₁‖ := lt_of_lt_of_le (by rw [hna]; exact hr) (hI₁ I₀ hI₀S)
  have hle : ∀ I, ‖a I‖ ≤ ‖a I₁‖ := fun I => by
    by_cases h : I ∈ S
    · exact hI₁ I h
    · have := (not_congr (hmemS I)).1 h; push Not at this; linarith
  have ha1 : a I₁ ≠ 0 := by intro h; rw [h, norm_zero] at hM; linarith
  set Qp : MvPolynomial σ Q := ∑ I ∈ S, MvPolynomial.monomial I (a I / a I₁) with hQp
  have hcQ : ∀ J, Qp.coeff J = if J ∈ S then a J / a I₁ else 0 := fun J => by
    simp only [hQp, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hQ1 : ∀ J, ‖Qp.coeff J‖ ≤ 1 := fun J => by
    rw [hcQ]; split_ifs
    · rw [norm_div]; exact div_le_one_of_le₀ (hle J) (norm_nonneg _)
    · simp
  have hQI : ‖Qp.coeff I₁‖ = 1 := by
    rw [hcQ, if_pos hI₁S, div_self ha1, norm_one]
  obtain ⟨u, hu1, hu⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_norm_eval_eq_one Qp hQ1 hQI
  have hz : ∀ m, ‖t * u m‖ < 1 := fun m => by
    rw [norm_mul, ht]
    calc r * ‖u m‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hu1 m) hr0.le
      _ < 1 := by linarith
  refine ⟨fun m => t * u m, hz, ?_⟩
  set T : (σ →₀ ℕ) → Q := fun I => a I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I with hT
  have hterm : ∀ I, coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => t * u m) I = T I := fun I => by
    simp only [hT, ha, monomialEval_const_mul]; ring
  have hsumm : Summable T := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz hf; simpa only [hterm] using this
  have heval : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => t * u m) f = ∑' I, T I := by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]; simp only [hterm]
  have hpoly : a I₁ * MvPolynomial.eval u Qp = ∑' I, if I ∈ S then T I else 0 := by
    rw [tsum_eq_sum (s := S) (fun b hb => if_neg hb), Finset.sum_ite_of_true (fun _ h => h)]
    simp only [hQp, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum, hT, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]
    refine Finset.sum_congr rfl fun I _ => ?_
    field_simp
  have hs2 : Summable fun I => if I ∈ S then T I else 0 :=
    summable_of_ne_finset_zero (s := S) fun b hb => if_neg hb
  have hdiff : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => t * u m) f =
      a I₁ * MvPolynomial.eval u Qp + ∑' I, (T I - if I ∈ S then T I else 0) := by
    rw [heval, hpoly, hsumm.tsum_sub hs2]; ring
  rw [hdiff]
  refine lt_norm_add_of_lt_norm_of_norm_le ?_ ?_
  · rw [norm_mul, hu, mul_one]; exact hM
  · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hρ0.le fun I => ?_
    by_cases h : I ∈ S
    · simp [h, hρ0.le]
    · rw [if_neg h, sub_zero, hT, norm_mul]
      have h1 : ‖a I‖ < ρ := by
        have := (not_congr (hmemS I)).1 h; push Not at this; exact this
      have h2 : ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I‖ ≤ 1 := by
        have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one hu1 I; rwa [one_pow] at this
      calc ‖a I‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I‖ ≤ ‖a I‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ ρ := by linarith

lemma exists_lt_norm_evalTsum_of_lt_supNorm [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) {f : MvPowerSeries σ Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {ρ : ℝ}
    (hρ : ρ < Desingularization.NonarchimedeanAnalysis.supNorm f) : ∃ z : σ → Q, (∀ m, ‖z m‖ < 1) ∧ ρ < ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ := by
  rcases lt_or_ge ρ 0 with h | h
  · exact ⟨0, fun m => by simp, lt_of_lt_of_le h (norm_nonneg _)⟩
  · obtain ⟨z, hz, hz'⟩ := exists_lt_norm_evalTsum_of_pos_of_lt_supNorm hon hf (ρ := (ρ + Desingularization.NonarchimedeanAnalysis.supNorm f) / 2)
      (by linarith) (by linarith)
    exact ⟨z, hz, by linarith⟩

end

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

def IsIntegralSeries (f : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma isIntegralSeries_one : IsIntegralSeries (1 : MvPowerSeries σ Q) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma isIntegralSeries_mul {f g : MvPowerSeries σ Q} (hf : IsIntegralSeries f) (hg : IsIntegralSeries g) : IsIntegralSeries (f * g) := fun I => by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I
  simpa using this

lemma isIntegralSeries_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i, IsIntegralSeries (f i)) :
    IsIntegralSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegralSeries_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact isIntegralSeries_mul (h a) ih

lemma isIntegralSeries_pow {f : MvPowerSeries σ Q} (hf : IsIntegralSeries f) (n : ℕ) : IsIntegralSeries (f ^ n) := by
  have := isIntegralSeries_prod (Finset.range n) (fun _ => f) (fun _ => hf)
  simpa using this

variable (a : Fin j → MvPowerSeries σ Q)

lemma isIntegralSeries_prod_pow (ha1 : ∀ i, IsIntegralSeries (a i)) (d : Fin j →₀ ℕ) :
    IsIntegralSeries (d.prod fun s e => a s ^ e) :=
  isIntegralSeries_prod _ _ fun i => isIntegralSeries_pow (ha1 i) _

lemma coeff_prod_pow_eq_zero_of_degree_lt (ha0 : ∀ i, constantCoeff (a i) = 0) {d : Fin j →₀ ℕ} {e : σ →₀ ℕ}
    (h : e.degree < d.degree) : coeff e (d.prod fun s e => a s ^ e) = 0 := by
  apply coeff_of_lt_order
  have h1 : ((d.degree : ℕ) : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
    rw [Finsupp.prod]
    refine le_trans ?_ (le_order_prod _ _)
    rw [show ((d.degree : ℕ) : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) by
      simp [Finsupp.degree_apply]]
    exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (ha0 i)
  exact lt_of_lt_of_le (by exact_mod_cast h) h1

lemma norm_coeff_subst_le (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IsIntegralSeries (a i))
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C) (e : σ →₀ ℕ) :
    ‖coeff e (subst a g)‖ ≤ C := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d g‖ * ‖coeff e (d.prod fun s e => a s ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hg d) (isIntegralSeries_prod_pow a ha1 d e) (norm_nonneg _) hC
    _ = C := mul_one C

lemma coeff_subst_eq_zero_of_degree_lt (ha0 : ∀ i, constantCoeff (a i) = 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} {N : ℕ}
    (hg : ∀ I : Fin j →₀ ℕ, I.degree < N → coeff I g = 0) {e : σ →₀ ℕ} (he : e.degree < N) :
    coeff e (subst a g) = 0 := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d.degree < N
  · rw [hg d hd, zero_smul]
  · rw [coeff_prod_pow_eq_zero_of_degree_lt a ha0 (lt_of_lt_of_le he (not_lt.1 hd)), smul_zero]

lemma hasBoundedCoeffs_subst (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IsIntegralSeries (a i)) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a g) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm g, norm_coeff_subst_le a ha0 ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg)⟩

lemma supNorm_subst_le (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IsIntegralSeries (a i)) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.supNorm (subst a g) ≤ Desingularization.NonarchimedeanAnalysis.supNorm g :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (norm_coeff_subst_le a ha0 ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg))

omit [IsUltrametricDist Q] in
lemma norm_evalTsum_le_mul_pow_of_coeff_eq_zero [IsUltrametricDist Q] {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ ρ) {g : MvPowerSeries σ Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C)
    {N : ℕ} (hz : ∀ I : σ →₀ ℕ, I.degree < N → coeff I g = 0) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b g‖ ≤ C * ρ ^ N := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  by_cases hI : I.degree < N
  · rw [hz I hI, zero_mul, norm_zero]; exact mul_nonneg hC (pow_nonneg hρ0 _)
  · rw [norm_mul]
    exact mul_le_mul (hg I) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hb I).trans
      (pow_le_pow_of_le_one hρ0 hρ1 (not_lt.1 hI))) (norm_nonneg _) hC

end

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
