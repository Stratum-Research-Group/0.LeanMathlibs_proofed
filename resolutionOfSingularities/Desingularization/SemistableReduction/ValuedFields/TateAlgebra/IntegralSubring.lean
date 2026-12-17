import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma monomial_smul (t : Q) (u : σ → Q) (I : σ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => t * u m) I = t ^ I.degree * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial u I := by
  classical
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

lemma gt_of_ultrametric {x y : Q} {ρ : ℝ} (hx : ρ < ‖x‖) (hy : ‖y‖ ≤ ρ) : ρ < ‖x + y‖ := by
  by_contra h
  push Not at h
  have hm : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
    have := IsUltrametricDist.norm_add_le_max (x + y) (-y)
    simpa using this
  have h2 := lt_of_lt_of_le hx hm
  rcases le_total ‖x + y‖ ‖y‖ with hh | hh
  · rw [max_eq_right hh] at h2; linarith
  · rw [max_eq_left hh] at h2; linarith

lemma exists_radius {c ρ : ℝ} (d : ℕ) (h : ρ < c) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ρ < c * r ^ d := by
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

lemma exists_point_gt_of_pos [Infinite (IsLocalRing.ResidueField (stalk Q))]
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) {f : MvPowerSeries σ Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f) : ∃ z : σ → Q, (∀ m, ‖z m‖ < 1) ∧ ρ < ‖evalAt z f‖ := by
  classical
  obtain ⟨I₀, hI₀⟩ := exists_lt_norm_coeff_of_lt_supNorm hf hρ
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius I₀.degree hI₀
  obtain ⟨t, ht⟩ := hon r hr0.le
  set a : (σ →₀ ℕ) → Q := fun I => coeff I f * t ^ I.degree with ha
  have hna : ∀ I, ‖a I‖ = ‖coeff I f‖ * r ^ I.degree := fun I => by
    simp [ha, norm_mul, norm_pow, ht]
  have hab : ∀ I, ‖a I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f * r ^ I.degree := fun I => by
    rw [hna]; exact mul_le_mul_of_nonneg_right (norm_coeff_le_supNorm hf I) (pow_nonneg hr0.le _)
  have hSf : {I | ρ ≤ ‖a I‖}.Finite := finite_ge_of_geometric_bound hr0.le hr1 hab ρ hρ0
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
  obtain ⟨u, hu1, hu⟩ := exists_norm_evalAt_eq_one Qp hQ1 hQI
  have hz : ∀ m, ‖t * u m‖ < 1 := fun m => by
    rw [norm_mul, ht]; calc r * ‖u m‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hu1 m) hr0.le
      _ < 1 := by linarith
  refine ⟨fun m => t * u m, hz, ?_⟩
  set T : (σ →₀ ℕ) → Q := fun I => a I * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial u I with hT
  have hterm : ∀ I, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => t * u m) I = T I := fun I => by
    simp only [hT, ha, monomial_smul]; ring
  have hsumm : Summable T := by
    have := summable_eval hz hf; simpa only [hterm] using this
  have heval : evalAt (fun m => t * u m) f = ∑' I, T I := by
    rw [eval_eq_tsum]; simp only [hterm]
  have hpoly : a I₁ * MvPolynomial.eval u Qp = ∑' I, if I ∈ S then T I else 0 := by
    rw [tsum_eq_sum (s := S) (fun b hb => if_neg hb), Finset.sum_ite_of_true (fun _ h => h)]
    simp only [hQp, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum, hT, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial]
    refine Finset.sum_congr rfl fun I _ => ?_
    field_simp
  have hs2 : Summable fun I => if I ∈ S then T I else 0 :=
    summable_of_ne_finset_zero (s := S) fun b hb => if_neg hb
  have hdiff : evalAt (fun m => t * u m) f =
      a I₁ * MvPolynomial.eval u Qp + ∑' I, (T I - if I ∈ S then T I else 0) := by
    rw [heval, hpoly, hsumm.tsum_sub hs2]; ring
  rw [hdiff]
  refine gt_of_ultrametric ?_ ?_
  · rw [norm_mul, hu, mul_one]; exact hM
  · refine norm_tsum_le_of_le hρ0.le fun I => ?_
    by_cases h : I ∈ S
    · simp [h, hρ0.le]
    · rw [if_neg h, sub_zero, hT, norm_mul]
      have h1 : ‖a I‖ < ρ := by have := (not_congr (hmemS I)).1 h; push Not at this; exact this
      have h2 : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial u I‖ ≤ 1 := by
        have := norm_monomial_le zero_le_one hu1 I; rwa [one_pow] at this
      calc ‖a I‖ * ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial u I‖ ≤ ‖a I‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ ρ := by linarith

lemma exists_point_gt [Infinite (IsLocalRing.ResidueField (stalk Q))]
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) {f : MvPowerSeries σ Q} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) {ρ : ℝ}
    (hρ : ρ < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f) : ∃ z : σ → Q, (∀ m, ‖z m‖ < 1) ∧ ρ < ‖evalAt z f‖ := by
  rcases lt_or_ge ρ 0 with h | h
  · exact ⟨0, fun m => by simp, lt_of_lt_of_le h (norm_nonneg _)⟩
  · obtain ⟨z, hz, hz'⟩ := exists_point_gt_of_pos hon hf (ρ := (ρ + Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f) / 2)
      (by linarith) (by linarith)
    exact ⟨z, hz, by linarith⟩

end

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

def integralElements (f : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma integralSubring_one : integralElements (1 : MvPowerSeries σ Q) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma integralSubring_mul {f g : MvPowerSeries σ Q} (hf : integralElements f) (hg : integralElements g) : integralElements (f * g) := fun I => by
  classical
  have := norm_coeff_mul_le zero_le_one zero_le_one hf hg I
  simpa using this

lemma integralSubring_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i, integralElements (f i)) :
    integralElements (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integralSubring_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact integralSubring_mul (h a) ih

lemma integralSubring_pow {f : MvPowerSeries σ Q} (hf : integralElements f) (n : ℕ) : integralElements (f ^ n) := by
  have := integralSubring_prod (Finset.range n) (fun _ => f) (fun _ => hf)
  simpa using this

variable (a : Fin j → MvPowerSeries σ Q)

lemma integralSubring_power (ha1 : ∀ i, integralElements (a i)) (d : Fin j →₀ ℕ) :
    integralElements (d.prod fun s e => a s ^ e) :=
  integralSubring_prod _ _ fun i => integralSubring_pow (ha1 i) _

lemma coeff_power_eq_zero (ha0 : ∀ i, constantCoeff (a i) = 0) {d : Fin j →₀ ℕ} {e : σ →₀ ℕ}
    (h : e.degree < d.degree) : coeff e (d.prod fun s e => a s ^ e) = 0 := by
  apply coeff_of_lt_order
  have h1 : ((d.degree : ℕ) : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
    rw [Finsupp.prod]
    refine le_trans ?_ (le_order_prod _ _)
    rw [show ((d.degree : ℕ) : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) by
      simp [Finsupp.degree_apply]]
    exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (ha0 i)
  exact lt_of_lt_of_le (by exact_mod_cast h) h1

lemma norm_coeff_subst_le (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, integralElements (a i))
    {g : series j Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C) (e : σ →₀ ℕ) :
    ‖coeff e (subst a g)‖ ≤ C := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d g‖ * ‖coeff e (d.prod fun s e => a s ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hg d) (integralSubring_power a ha1 d e) (norm_nonneg _) hC
    _ = C := mul_one C

lemma coeff_subst_eq_zero (ha0 : ∀ i, constantCoeff (a i) = 0) {g : series j Q} {N : ℕ}
    (hg : ∀ I : Fin j →₀ ℕ, I.degree < N → coeff I g = 0) {e : σ →₀ ℕ} (he : e.degree < N) :
    coeff e (subst a g) = 0 := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d.degree < N
  · rw [hg d hd, zero_smul]
  · rw [coeff_power_eq_zero a ha0 (lt_of_lt_of_le he (not_lt.1 hd)), smul_zero]

lemma hasBoundedCoeffs_subst (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, integralElements (a i)) {g : series j Q}
    (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (subst a g) :=
  ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g, norm_coeff_subst_le a ha0 ha1 (supNorm_nonneg _) (norm_coeff_le_supNorm hg)⟩

lemma supNorm_subst_le (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, integralElements (a i)) {g : series j Q}
    (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst a g) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g :=
  supNorm_le (supNorm_nonneg _) (norm_coeff_subst_le a ha0 ha1 (supNorm_nonneg _) (norm_coeff_le_supNorm hg))

omit [IsUltrametricDist Q] in
lemma norm_evalAt_tail [IsUltrametricDist Q] {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ ρ) {g : MvPowerSeries σ Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C)
    {N : ℕ} (hz : ∀ I : σ →₀ ℕ, I.degree < N → coeff I g = 0) : ‖evalAt b g‖ ≤ C * ρ ^ N := by
  rw [eval_eq_tsum]
  refine norm_tsum_le_of_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  by_cases hI : I.degree < N
  · rw [hz I hI, zero_mul, norm_zero]; exact mul_nonneg hC (pow_nonneg hρ0 _)
  · rw [norm_mul]
    exact mul_le_mul (hg I) ((norm_monomial_le hρ0 hb I).trans
      (pow_le_pow_of_le_one hρ0 hρ1 (not_lt.1 hI))) (norm_nonneg _) hC

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
