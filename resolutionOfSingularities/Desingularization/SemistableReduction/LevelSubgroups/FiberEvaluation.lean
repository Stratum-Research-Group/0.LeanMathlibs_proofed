import Desingularization.SemistableReduction.LevelSubgroups.FiberCoefficientExpansion
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}

lemma eval_sum_of_isBounded {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i)) : Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

lemma fiberAt_sum_extendVars_mul_eq_sum_smul (hj : j ≤ n) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (G : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (hc : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c s)) (hG : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G s)) :
    restrictFiberAt hj x (∑ s, extendVars hj (c s) * G s) = ∑ s, Desingularization.NonarchimedeanAnalysis.evalTsum x (c s) • restrictFiberAt hj x (G s) := by
  ext I
  rw [coeff_fiberAt_eq_evalTsum_fiberCoeff, ← linearMapFiberCoeff_apply, map_sum, map_sum]
  simp only [linearMapFiberCoeff_apply, fiberCoeff_extendVars_mul_eq_mul, coeff_smul, coeff_fiberAt_eq_evalTsum_fiberCoeff]
  rw [eval_sum_of_isBounded hx _ _ fun s => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hc s) (hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj (hG s) I)]
  apply Finset.sum_congr rfl
  intro s _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (hc s) (hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj (hG s) I)]

lemma norm_coeff_fiberAt_le (hj : j ≤ n) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : ‖coeff I (restrictFiberAt hj x F)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
  rw [coeff_fiberAt_eq_evalTsum_fiberCoeff]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) _ (hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj hF I)).trans (supNorm_fiberCoeff_le_supNorm hj hF I)

lemma hasBoundedCoeffs_fiberAt_of_hasBoundedCoeffs (hj : j ≤ n) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictFiberAt hj x F) := ⟨_, norm_coeff_fiberAt_le hj hx hF⟩

lemma supNorm_fiberAt_le_supNorm (hj : j ≤ n) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.supNorm (restrictFiberAt hj x F) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) (norm_coeff_fiberAt_le hj hx hF)

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma evalMonomial_const_mul (c : P) (u : Fin j → P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => c * u m) I = c ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

lemma exists_pos_lt_one_lt_mul_pow {c a : ℝ} (hca : a < c) (d : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ a < c * r ^ d := by
  by_contra h
  push_neg at h
  exact absurd (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := d) fun r h0 h1 => h r h0 h1) (not_le.2 hca)

lemma exists_mem_polydisc_supNorm_sub_lt_norm_eval (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x ∧ Desingularization.NonarchimedeanAnalysis.supNorm g - ε < ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g‖ := by
  classical
  by_cases hs : Desingularization.NonarchimedeanAnalysis.supNorm g - ε < 0
  · exact ⟨0, fun m => by simp, hs.trans_le (norm_nonneg _)⟩
  push_neg at hs
  set s := Desingularization.NonarchimedeanAnalysis.supNorm g with hsdef
  have hs0 : 0 < s := by linarith
  obtain ⟨I0, hI0⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hg (c := s - ε / 2) (by linarith)
  have hne : g ≠ 0 := by
    rintro rfl; rw [map_zero, norm_zero] at hI0; linarith
  obtain ⟨r, hr0, hr1, hr⟩ := exists_pos_lt_one_lt_mul_pow (a := s - ε) (c := ‖coeff I0 g‖) (by linarith) I0.degree
  obtain ⟨lam, hlam⟩ := honto r hr0.le
  obtain ⟨I1, hw1, hmax, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_max_weightedCoeffNorm hg hne hr0 hr1
  set M := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I1 with hM
  have hM0 : s - ε < M := hr.trans_le (hmax I0)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hw1 hs0) hr1
  have hsN : s * r ^ N < M := by
    have := mul_lt_mul_of_pos_left hN hs0; rwa [mul_div_cancel₀ _ hs0.ne'] at this
  have hwt : ∀ I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I ≤ s * r ^ I.degree := fun I =>
    mul_le_mul_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg I) (pow_nonneg hr0.le _)
  have hdeg : ∀ I : Fin j →₀ ℕ, N < I.degree → s * r ^ I.degree ≤ s * r ^ N := fun I hI =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hI.le) hs0.le
  obtain ⟨mu, hmu⟩ := honto M hw1.le
  have hmu0 : mu ≠ 0 := by rintro rfl; rw [norm_zero] at hmu; linarith
  let F : Finset (Fin j →₀ ℕ) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset
  have hF : ∀ I, I ∈ F ↔ I.degree ≤ N := fun I => by simp [F]
  let a : (Fin j →₀ ℕ) → P := fun I => coeff I g * lam ^ I.degree / mu
  let Q : MvPolynomial (Fin j) P := ∑ I ∈ F, MvPolynomial.monomial I (a I)
  have hQc : ∀ I, Q.coeff I = if I ∈ F then a I else 0 := fun I => by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hna : ∀ I, ‖a I‖ = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm r g I / M := fun I => by
    simp only [a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.weightedCoeffNorm, norm_div, norm_mul, norm_pow, hlam, hmu]
  have hI1F : I1 ∈ F := by
    rw [hF]; by_contra h; push_neg at h
    have := (hwt I1).trans (hdeg I1 h); linarith
  have hQ1 : ∀ I, ‖Q.coeff I‖ ≤ 1 := fun I => by
    rw [hQc]; split_ifs
    · rw [hna, div_le_one hw1]; exact hmax I
    · simp
  have hQI1 : ‖Q.coeff I1‖ = 1 := by rw [hQc, if_pos hI1F, hna, div_self hw1.ne']
  obtain ⟨u, hu1, hQu⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_norm_eval_eq_one Q hQ1 hQI1
  set x : Fin j → P := fun m => lam * u m with hx
  have hxr : ∀ m, ‖x m‖ ≤ r := fun m => by
    rw [hx, norm_mul, hlam]; exact mul_le_of_le_one_right hr0.le (hu1 m)
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => (hxr m).trans_lt hr1
  refine ⟨x, hxD, ?_⟩
  have hsum := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hxD hg
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hsum.sum_add_tsum_compl (s := F)]
  have hfin : ∑ I ∈ F, coeff I g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I = mu * MvPolynomial.eval u Q := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro I _
    rw [hx, evalMonomial_const_mul]; simp only [a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; field_simp
  have hA : ‖mu * MvPolynomial.eval u Q‖ = M := by rw [norm_mul, hmu, hQu, mul_one]
  have hB : ‖∑' I : ↑((F : Set (Fin j →₀ ℕ))ᶜ), coeff (I : Fin j →₀ ℕ) g * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I‖ ≤ s * r ^ N := by
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hs0.le (pow_nonneg hr0.le _))
    intro I
    have hI : N < (I : Fin j →₀ ℕ).degree := by
      have := I.2; simp only [Set.mem_compl_iff, Finset.mem_coe, hF, not_le] at this; exact this
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_monomialEval_le hr0.le hxr hg _).trans ((hdeg _ hI))
  rw [hfin, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hA]; linarith), hA]
  exact hM0.trans_le (le_max_left _ _)

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
