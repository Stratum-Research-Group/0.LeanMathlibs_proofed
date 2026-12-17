import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientSequence
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}

lemma eval_sum {a : Fin j → P} (ha : IsInDomain a) {ι : Type*} (s : Finset ι) (f : ι → series j P)
    (hf : ∀ i, IsBounded (f i)) : evalAt a (∑ i ∈ s, f i) = ∑ i ∈ s, evalAt a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SeriesComposition.eval_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      SeriesComposition.eval_add ha (hf i) (SeriesComposition.hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

lemma fiberAt_sum (hj : j ≤ n) {x : Fin j → P} (hx : IsInDomain x) {r : ℕ} (c : Fin r → series j P) (G : Fin r → series n P)
    (hc : ∀ s, IsBounded (c s)) (hG : ∀ s, IsBounded (G s)) :
    fiberAt hj x (∑ s, chartLift hj (c s) * G s) = ∑ s, evalAt x (c s) • fiberAt hj x (G s) := by
  ext I
  rw [coeff_fiberAt, ← coeffSeqLinear_apply, map_sum, map_sum]
  simp only [coeffSeqLinear_apply, coeffSeq_lift_mul, coeff_smul, coeff_fiberAt]
  rw [eval_sum hx _ _ fun s => SeriesComposition.hasBoundedCoeffs_mul (hc s) (hasBoundedCoeffs_coeffSeq hj (hG s) I)]
  apply Finset.sum_congr rfl
  intro s _
  rw [SeriesComposition.eval_mul hx (hc s) (hasBoundedCoeffs_coeffSeq hj (hG s) I)]

lemma norm_coeff_fiberAt_le (hj : j ≤ n) {x : Fin j → P} (hx : IsInDomain x) {F : series n P} (hF : IsBounded F)
    (I : valuationVector n j →₀ ℕ) : ‖coeff I (fiberAt hj x F)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F := by
  rw [coeff_fiberAt]
  exact (SeriesComposition.norm_eval_le (fun m => (hx m).le) _ (hasBoundedCoeffs_coeffSeq hj hF I)).trans (supNorm_coeffSeq_le hj hF I)

lemma hasBoundedCoeffs_fiberAt (hj : j ≤ n) {x : Fin j → P} (hx : IsInDomain x) {F : series n P} (hF : IsBounded F) :
    IsBounded (fiberAt hj x F) := ⟨_, norm_coeff_fiberAt_le hj hx hF⟩

lemma supNorm_fiberAt_le (hj : j ≤ n) {x : Fin j → P} (hx : IsInDomain x) {F : series n P} (hF : IsBounded F) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (fiberAt hj x F) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm F :=
  SeriesComposition.supNorm_le (SeriesComposition.supNorm_nonneg F) (norm_coeff_fiberAt_le hj hx hF)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma monomial_smul (c : P) (u : Fin j → P) (I : Fin j →₀ ℕ) :
    SeriesComposition.monomial (fun m => c * u m) I = c ^ I.degree * SeriesComposition.monomial u I := by
  classical
  simp only [SeriesComposition.monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

lemma exists_radius_lt {c a : ℝ} (hca : a < c) (d : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ a < c * r ^ d := by
  by_contra h
  push_neg at h
  exact absurd (SeriesComposition.le_of_pow_le_pow (n := d) fun r h0 h1 => h r h0 h1) (not_le.2 hca)

lemma exists_eval_gt (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))] {g : series j P} (hg : IsBounded g) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin j → P, IsInDomain x ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g - ε < ‖evalAt x g‖ := by
  classical
  by_cases hs : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g - ε < 0
  · exact ⟨0, fun m => by simp, hs.trans_le (norm_nonneg _)⟩
  push_neg at hs
  set s := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g with hsdef
  have hs0 : 0 < s := by linarith
  obtain ⟨I0, hI0⟩ := SeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hg (c := s - ε / 2) (by linarith)
  have hne : g ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hI0
    linarith
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius_lt (a := s - ε) (c := ‖coeff I0 g‖) (by linarith) I0.degree
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  obtain ⟨I1, hw1, hmax, -⟩ := SeriesComposition.exists_max_weight hg hne hr0 hr1
  set M := SeriesComposition.weight r g I1 with hM
  have hM0 : s - ε < M := hr.trans_le (hmax I0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hw1 hs0) hr1
  have hsN : s * r ^ N < M := by
    have := mul_lt_mul_of_pos_left hN hs0
    rwa [mul_div_cancel₀ _ hs0.ne'] at this
  have hwt : ∀ I, SeriesComposition.weight r g I ≤ s * r ^ I.degree := fun I =>
    mul_le_mul_of_nonneg_right (SeriesComposition.norm_coeff_le_supNorm hg I) (pow_nonneg hr0.le _)
  have hdeg : ∀ I : Fin j →₀ ℕ, N < I.degree → s * r ^ I.degree ≤ s * r ^ N := fun I hI =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hI.le) hs0.le
  obtain ⟨mu, hmu⟩ := honto M hw1.le
  have hmu0 : mu ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hmu
    linarith
  let F : Finset (Fin j →₀ ℕ) := (SeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset
  have hF : ∀ I, I ∈ F ↔ I.degree ≤ N := fun I => by simp [F]
  let a : (Fin j →₀ ℕ) → P := fun I => coeff I g * lam ^ I.degree / mu
  let Q : MvPolynomial (Fin j) P := ∑ I ∈ F, MvPolynomial.monomial I (a I)
  have hQc : ∀ I, Q.coeff I = if I ∈ F then a I else 0 := fun I => by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hna : ∀ I, ‖a I‖ = SeriesComposition.weight r g I / M := fun I => by
    simp only [a, SeriesComposition.weight, norm_div, norm_mul, norm_pow, hlam, hmu]
  have hI1F : I1 ∈ F := by
    rw [hF]
    by_contra h
    push_neg at h
    have := (hwt I1).trans (hdeg I1 h)
    linarith
  have hQ1 : ∀ I, ‖Q.coeff I‖ ≤ 1 := fun I => by
    rw [hQc]
    split_ifs
    · rw [hna, div_le_one hw1]
      exact hmax I
    · simp
  have hQI1 : ‖Q.coeff I1‖ = 1 := by rw [hQc, if_pos hI1F, hna, div_self hw1.ne']
  obtain ⟨u, hu1, hQu⟩ := SeriesComposition.exists_norm_evalAt_eq_one Q hQ1 hQI1
  set x : Fin j → P := fun m => lam * u m with hx
  have hxr : ∀ m, ‖x m‖ ≤ r := fun m => by
    rw [hx, norm_mul, hlam]
    exact mul_le_of_le_one_right hr0.le (hu1 m)
  have hxD : IsInDomain x := fun m => (hxr m).trans_lt hr1
  refine ⟨x, hxD, ?_⟩
  have hsum := SeriesComposition.summable_eval hxD hg
  rw [SeriesComposition.eval_eq_tsum, ← hsum.sum_add_tsum_compl (s := F)]
  have hfin : ∑ I ∈ F, coeff I g * SeriesComposition.monomial x I = mu * MvPolynomial.eval u Q := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    rw [hx, monomial_smul]
    simp only [a, SeriesComposition.monomial]
    field_simp
  have hA : ‖mu * MvPolynomial.eval u Q‖ = M := by rw [norm_mul, hmu, hQu, mul_one]
  have hB : ‖∑' I : ↑((F : Set (Fin j →₀ ℕ))ᶜ), coeff (I : Fin j →₀ ℕ) g * SeriesComposition.monomial x I‖ ≤ s * r ^ N := by
    apply SeriesComposition.norm_tsum_le_of_le (mul_nonneg hs0.le (pow_nonneg hr0.le _))
    intro I
    have hI : N < (I : Fin j →₀ ℕ).degree := by
      have := I.2
      simp only [Set.mem_compl_iff, Finset.mem_coe, hF, not_le] at this
      exact this
    exact (SeriesComposition.norm_term_le hr0.le hxr hg _).trans (hdeg _ hI)
  rw [hfin, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hA]; linarith), hA]
  exact hM0.trans_le (le_max_left _ _)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
