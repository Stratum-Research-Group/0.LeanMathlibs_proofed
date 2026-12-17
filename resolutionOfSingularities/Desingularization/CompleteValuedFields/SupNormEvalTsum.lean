import Desingularization.CompleteValuedFields.PolydiscAutomorphism
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _)
    (by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialEval_const_mul (π : P) (u' : Fin j → P) (I : Fin j →₀ ℕ) :
    monomialEval (fun m => π * u' m) I = π ^ I.degree * monomialEval u' I := by
  simp only [monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

lemma exists_pos_lt_one_lt_mul_pow {c x : ℝ} (n : ℕ) (h : c < x) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c < x * r ^ n := by
  by_contra h'
  push Not at h'
  exact absurd (le_of_forall_mul_pow_le (n := n) fun r h0 h1 => h' r h0 h1) (not_le.2 h)

variable [CompleteSpace P] [Infinite (IsLocalRing.ResidueField (ringOfIntegers P))]

theorem exists_lt_norm_evalTsum_of_surjective_norm (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {f : Polydisc.PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) {c : ℝ} (hc : c < supNorm f) : ∃ a, Polydisc.InOpenUnitPolydisc a ∧ c < ‖evalTsum a f‖ := by
  classical
  by_cases hc0 : c < 0
  · exact ⟨0, fun m => by simp, hc0.trans_le (norm_nonneg _)⟩
  push Not at hc0
  have hf0 : f ≠ 0 := fun h => by rw [h, supNorm_zero] at hc; linarith
  obtain ⟨I₀, hI₀⟩ := exists_lt_norm_coeff_of_lt_supNorm hf hc
  obtain ⟨r, hr0, hr1, hcr⟩ := exists_pos_lt_one_lt_mul_pow I₀.degree hI₀
  obtain ⟨I₁, hpos, hmax, -⟩ := exists_max_weightedCoeffNorm hf hf0 hr0 hr1
  set M := weightedCoeffNorm r f I₁ with hM
  have hcM : c < M := hcr.trans_le (hmax I₀)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hpos (supNorm_pos hf hf0)) hr1
  have hN' : supNorm f * r ^ N < M := by rwa [lt_div_iff₀' (supNorm_pos hf hf0)] at hN
  have hout : ∀ I : Fin j →₀ ℕ, N < I.degree → weightedCoeffNorm r f I ≤ supNorm f * r ^ N := fun I hI =>
    mul_le_mul (norm_coeff_le_supNorm hf I) (pow_le_pow_of_le_one hr0.le hr1.le hI.le) (pow_nonneg hr0.le _)
      (supNorm_nonneg _)
  set S := (finite_setOf_degree_le (σ := Fin j) N).toFinset with hS
  set A := S.filter fun I => weightedCoeffNorm r f I = M with hA
  set B := S \ A with hB
  have memS : ∀ I, I ∈ S ↔ I.degree ≤ N := fun I => by simp [hS]
  have hI₁A : I₁ ∈ A := by
    rw [hA, Finset.mem_filter, memS]
    exact ⟨by by_contra h; push Not at h; linarith [hout I₁ h, hM], rfl⟩
  obtain ⟨M2, hM2lt, hM2⟩ : ∃ M2 : ℝ, M2 < M ∧ ∀ I ∈ B, weightedCoeffNorm r f I ≤ M2 := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨0, hpos, fun I hI => by simp [hBe] at hI⟩
    · obtain ⟨I2, hI2, hI2max⟩ := B.exists_max_image (weightedCoeffNorm r f) hBne
      refine ⟨weightedCoeffNorm r f I2, ?_, hI2max⟩
      simp only [hB, hA, Finset.mem_sdiff, Finset.mem_filter, not_and] at hI2
      exact lt_of_le_of_ne (hmax I2) (hI2.2 hI2.1)
  set M' := max (supNorm f * r ^ N) M2 with hM'
  have hM'M : M' < M := max_lt hN' hM2lt
  have hbound : ∀ I, I ∉ A → weightedCoeffNorm r f I ≤ M' := fun I hI => by
    by_cases hIS : I ∈ S
    · have : I ∈ B := Finset.mem_sdiff.2 ⟨hIS, hI⟩
      exact (hM2 I this).trans (le_max_right _ _)
    · rw [memS] at hIS; push Not at hIS; exact (hout I hIS).trans (le_max_left _ _)
  obtain ⟨π, hπ⟩ := honto r hr0.le
  set lam := coeff I₁ f * π ^ I₁.degree with hlam
  have hlamn : ‖lam‖ = M := by rw [hlam, norm_mul, norm_pow, hπ]; rfl
  have hlam0 : lam ≠ 0 := fun h => by rw [h, norm_zero] at hlamn; linarith
  let q : (Fin j →₀ ℕ) → P := fun I => coeff I f * π ^ I.degree / lam
  have hqn : ∀ I ∈ A, ‖q I‖ = 1 := fun I hI => by
    simp only [hA, Finset.mem_filter] at hI
    rw [norm_div, norm_mul, norm_pow, hπ, hlamn]
    have : ‖coeff I f‖ * r ^ I.degree = M := hI.2
    rw [this]; exact div_self hpos.ne'
  let Q : MvPolynomial (Fin j) P := ∑ I ∈ A, MvPolynomial.monomial I (q I)
  have hQc : ∀ I, Q.coeff I = if I ∈ A then q I else 0 := fun I => by
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  obtain ⟨u', hu'1, hu'Q⟩ := exists_norm_eval_eq_one Q (fun I => by
      rw [hQc]; split_ifs with h
      · exact (hqn I h).le
      · simp)
    (I₀ := I₁) (by rw [hQc, if_pos hI₁A, hqn I₁ hI₁A])
  set a : Fin j → P := fun m => π * u' m with ha
  have hna : ∀ m, ‖a m‖ ≤ r := fun m => by
    rw [ha, norm_mul, hπ]; exact mul_le_of_le_one_right hr0.le (hu'1 m)
  have hInD : Polydisc.InOpenUnitPolydisc a := fun m => (hna m).trans_lt hr1
  refine ⟨a, hInD, ?_⟩
  set t : (Fin j →₀ ℕ) → P := fun I => coeff I f * monomialEval a I with ht
  have hts : Summable t := summable_coeff_mul_monomialEval hInD hf
  set tA : (Fin j →₀ ℕ) → P := fun I => if I ∈ A then t I else 0 with htA
  have htAs : Summable tA := summable_of_ne_finset_zero (s := A) fun I hI => by simp [htA, hI]
  have hsplit : evalTsum a f = ∑ I ∈ A, t I + ∑' I, (t I - tA I) := by
    have e1 : ∑' I, tA I = ∑ I ∈ A, t I := by
      rw [tsum_eq_sum (s := A) (fun I hI => by simp [htA, hI])]
      exact Finset.sum_congr rfl fun I hI => by simp [htA, hI]
    rw [← e1, ← Summable.tsum_add htAs (hts.sub htAs)]
    show ∑' I, t I = _
    congr 1; funext I; ring
  have hSumEqEval : ∑ I ∈ A, t I = lam * MvPolynomial.eval u' Q := by
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [ht, ha, monomialEval_const_mul, q]
    rw [show (I.prod fun n e => u' n ^ e) = monomialEval u' I from rfl]
    field_simp
  have hAn : ‖∑ I ∈ A, t I‖ = M := by rw [hSumEqEval, norm_mul, hu'Q, mul_one, hlamn]
  have hrest : ‖∑' I, (t I - tA I)‖ ≤ M' := by
    refine norm_tsum_le_of_forall_norm_le ((le_max_left _ _).trans' (mul_nonneg (supNorm_nonneg _)
      (pow_nonneg hr0.le _))) fun I => ?_
    by_cases hI : I ∈ A
    · simp [htA, hI]; exact (le_max_left _ _).trans' (mul_nonneg (supNorm_nonneg _) (pow_nonneg hr0.le _))
    · simp only [htA, hI, if_false, sub_zero, ht, norm_mul]
      refine le_trans ?_ (hbound I hI)
      exact mul_le_mul_of_nonneg_left (norm_monomialEval_le_pow_degree hr0.le hna I) (norm_nonneg _)
  rw [hsplit]
  have key : M ≤ max ‖∑ I ∈ A, t I + ∑' I, (t I - tA I)‖ ‖∑' I, (t I - tA I)‖ := by
    rw [← hAn]
    have := IsUltrametricDist.norm_add_le_max (∑ I ∈ A, t I + ∑' I, (t I - tA I))
      (-∑' I, (t I - tA I))
    rwa [add_neg_cancel_right, norm_neg] at this
  rcases le_max_iff.1 key with h | h
  · exact hcM.trans_le h
  · exact absurd (h.trans hrest) (not_le.2 hM'M)

theorem eq_zero_of_forall_evalTsum_eq_zero_of_surjective_norm (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {f : Polydisc.PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) (h : ∀ a, Polydisc.InOpenUnitPolydisc a → evalTsum a f = 0) : f = 0 := by
  by_contra hne
  obtain ⟨a, ha, hlt⟩ := exists_lt_norm_evalTsum_of_surjective_norm honto hf (supNorm_pos hf hne)
  rw [h a ha, norm_zero] at hlt
  exact lt_irrefl _ hlt

theorem supNorm_eq_iSup_norm_evalTsum_of_surjective_norm (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {f : Polydisc.PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) : supNorm f = ⨆ a : {a : Fin j → P // Polydisc.InOpenUnitPolydisc a}, ‖evalTsum a.1 f‖ := by
  have hne : Nonempty {a : Fin j → P // Polydisc.InOpenUnitPolydisc a} := ⟨⟨0, fun m => by simp⟩⟩
  have hle : ∀ a : {a : Fin j → P // Polydisc.InOpenUnitPolydisc a}, ‖evalTsum a.1 f‖ ≤ supNorm f := fun a =>
    norm_evalTsum_le_supNorm (fun m => (a.2 m).le) f hf
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨a, ha, hgt⟩ := exists_lt_norm_evalTsum_of_surjective_norm honto hf hlt
    exact absurd (le_ciSup ⟨supNorm f, by rintro _ ⟨b, rfl⟩; exact hle b⟩ (⟨a, ha⟩ :
      {a : Fin j → P // Polydisc.InOpenUnitPolydisc a})) (not_le.2 hgt)
  · exact ciSup_le hle

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem exists_lt_norm_evalTsum_of_isLargeValuedField (hP : IsLargeValuedField k P) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) {c : ℝ}
    (hc : c < supNorm f) : ∃ a, Polydisc.InOpenUnitPolydisc a ∧ c < ‖evalTsum a f‖ :=
  have := completeSpace_of_sphericallyComplete hP.sph
  have := infinite_residueField_of_isLargeValuedField hP
  exists_lt_norm_evalTsum_of_surjective_norm hP.onto hf hc

theorem eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField (hP : IsLargeValuedField k P) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f)
    (h : ∀ a, Polydisc.InOpenUnitPolydisc a → evalTsum a f = 0) : f = 0 :=
  have := completeSpace_of_sphericallyComplete hP.sph
  have := infinite_residueField_of_isLargeValuedField hP
  eq_zero_of_forall_evalTsum_eq_zero_of_surjective_norm hP.onto hf h

theorem supNorm_eq_iSup_norm_evalTsum_of_isLargeValuedField (hP : IsLargeValuedField k P) {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    supNorm f = ⨆ a : {a : Fin j → P // Polydisc.InOpenUnitPolydisc a}, ‖evalTsum a.1 f‖ :=
  have := completeSpace_of_sphericallyComplete hP.sph
  have := infinite_residueField_of_isLargeValuedField hP
  supNorm_eq_iSup_norm_evalTsum_of_surjective_norm hP.onto hf

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
