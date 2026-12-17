import Desingularization.CompleteValuedFields.BoundedCoeffs

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma finite_setOf_degree_le (N : ℕ) : {I : σ →₀ ℕ | I.degree ≤ N}.Finite := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  apply (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : σ => N)).subset
  intro I hI
  rw [Set.mem_Iic, Finsupp.le_def]
  intro m
  rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  exact (Finsupp.le_degree m I).trans (by simpa using hI)

lemma le_of_forall_mul_pow_le {a b : ℝ} {n : ℕ} (h : ∀ r : ℝ, 0 < r → r < 1 → b * r ^ n ≤ a) : b ≤ a := by
  have ht : Filter.Tendsto (fun r : ℝ => b * r ^ n) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds (b * 1 ^ n)) :=
    ((continuous_const.mul (continuous_pow n)).tendsto 1).mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    simp
  simpa using le_of_tendsto ht (eventually_nhdsWithin_of_forall fun r hr => h r hr.1 hr.2)

noncomputable def weightedCoeffNorm (r : ℝ) (f : MvPowerSeries σ E) (I : σ →₀ ℕ) : ℝ := ‖coeff I f‖ * r ^ I.degree

lemma exists_max_weightedCoeffNorm {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hne : f ≠ 0) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1) : ∃ I, 0 < weightedCoeffNorm r f I ∧ (∀ J, weightedCoeffNorm r f J ≤ weightedCoeffNorm r f I) ∧
      ∀ J, weightedCoeffNorm r f J = weightedCoeffNorm r f I → toLex J ≤ toLex I := by
  classical
  obtain ⟨I₁, hI₁⟩ : ∃ I, coeff I f ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by ext I; simp [h I])
  have hw₁ : 0 < weightedCoeffNorm r f I₁ := mul_pos (norm_pos_iff.2 hI₁) (pow_pos hr0 _)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hw₁ (supNorm_pos hf hne)) hr
  have hN' : supNorm f * r ^ N < weightedCoeffNorm r f I₁ := by
    rwa [lt_div_iff₀' (supNorm_pos hf hne)] at hN
  have hout : ∀ J, N < J.degree → weightedCoeffNorm r f J < weightedCoeffNorm r f I₁ := fun J hJ =>
    lt_of_le_of_lt (mul_le_mul (norm_coeff_le_supNorm hf J) (pow_le_pow_of_le_one hr0.le hr.le hJ.le)
      (pow_nonneg hr0.le _) (supNorm_nonneg _)) hN'
  set S := (finite_setOf_degree_le (σ := σ) N).toFinset
  have hI₁S : I₁ ∈ S := by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    by_contra h
    exact lt_irrefl _ (hout I₁ (not_le.1 h))
  obtain ⟨I₀, hI₀S, hI₀⟩ := S.exists_max_image (weightedCoeffNorm r f) ⟨I₁, hI₁S⟩
  have hmax : ∀ J, weightedCoeffNorm r f J ≤ weightedCoeffNorm r f I₀ := fun J => by
    by_cases hJ : J ∈ S
    · exact hI₀ J hJ
    · simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hJ
      exact (hout J hJ).le.trans (hI₀ I₁ hI₁S)
  set A := S.filter fun J => weightedCoeffNorm r f J = weightedCoeffNorm r f I₀
  obtain ⟨I, hIA, hI⟩ := A.exists_max_image toLex ⟨I₀, by simp [A, hI₀S]⟩
  simp only [A, Finset.mem_filter] at hIA
  refine ⟨I, by rw [hIA.2]; exact hw₁.trans_le (hI₀ I₁ hI₁S), fun J => hIA.2 ▸ hmax J,
    fun J hJ => ?_⟩
  have hJS : J ∈ S := by
    by_contra h
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at h
    have := hout J h
    rw [hJ, hIA.2] at this
    exact absurd (hI₀ I₁ hI₁S) (not_le.2 this)
  exact hI J (by simp [A, hJS, hJ, hIA.2])

lemma norm_coeff_mul_lt_of_weightedCoeffNorm_max {f g : MvPowerSeries σ E} {r : ℝ} (hr0 : 0 < r) {I J : σ →₀ ℕ}
    (hI : 0 < weightedCoeffNorm r f I ∧ (∀ K, weightedCoeffNorm r f K ≤ weightedCoeffNorm r f I) ∧ ∀ K, weightedCoeffNorm r f K = weightedCoeffNorm r f I → toLex K ≤ toLex I)
    (hJ : 0 < weightedCoeffNorm r g J ∧ (∀ K, weightedCoeffNorm r g K ≤ weightedCoeffNorm r g J) ∧ ∀ K, weightedCoeffNorm r g K = weightedCoeffNorm r g J → toLex K ≤ toLex J)
    (p : (σ →₀ ℕ) × (σ →₀ ℕ)) (hp : p.1 + p.2 = I + J) (hne : p ≠ (I, J)) :
    ‖coeff p.1 f * coeff p.2 g‖ < ‖coeff I f * coeff J g‖ := by
  have hdeg : p.1.degree + p.2.degree = I.degree + J.degree := by
    rw [← map_add, ← map_add, hp]
  have key : weightedCoeffNorm r f p.1 * weightedCoeffNorm r g p.2 < weightedCoeffNorm r f I * weightedCoeffNorm r g J := by
    rcases (hI.2.1 p.1).lt_or_eq with h1 | h1
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hJ.2.1 p.2)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))) (mul_lt_mul_of_pos_right h1 hJ.1)
    rcases (hJ.2.1 p.2).lt_or_eq with h2 | h2
    · rw [h1]
      exact mul_lt_mul_of_pos_left h2 hI.1
    exfalso
    have l1 := hI.2.2 _ h1
    have l2 := hJ.2.2 _ h2
    rcases l1.lt_or_eq with l1 | l1
    · have := add_lt_add_of_lt_of_le l1 l2
      rw [← toLex_add, ← toLex_add, hp] at this
      exact lt_irrefl _ this
    · have e1 : p.1 = I := toLex.injective l1
      have e2 : p.2 = J := by
        rw [e1] at hp
        exact add_left_cancel hp
      exact hne (Prod.ext e1 e2)
  have hpos : 0 < r ^ (I.degree + J.degree) := pow_pos hr0 _
  rw [norm_mul, norm_mul, ← mul_lt_mul_iff_of_pos_right hpos]
  calc ‖coeff p.1 f‖ * ‖coeff p.2 g‖ * r ^ (I.degree + J.degree)
      = weightedCoeffNorm r f p.1 * weightedCoeffNorm r g p.2 := by rw [← hdeg, pow_add]; simp only [weightedCoeffNorm]; ring
    _ < weightedCoeffNorm r f I * weightedCoeffNorm r g J := key
    _ = _ := by rw [pow_add]; simp only [weightedCoeffNorm]; ring

lemma norm_coeff_mul_norm_coeff_le_supNorm_mul {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g)
    (I' J' : σ →₀ ℕ) : ‖coeff I' f‖ * ‖coeff J' g‖ ≤ supNorm (f * g) := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [supNorm_nonneg]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [supNorm_nonneg]
  apply le_of_forall_mul_pow_le (n := I'.degree + J'.degree)
  intro r hr0 hr
  obtain ⟨I, hI⟩ := exists_max_weightedCoeffNorm hf hf0 hr0 hr
  obtain ⟨J, hJ⟩ := exists_max_weightedCoeffNorm hg hg0 hr0 hr
  have heq : ‖coeff (I + J) (f * g)‖ = ‖coeff I f * coeff J g‖ := by
    rw [coeff_mul]
    refine IsNonarchimedean.apply_sum_eq_of_lt _ IsUltrametricDist.isNonarchimedean_norm
      norm_neg (k := (I, J)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_
    intro p hp hne
    exact norm_coeff_mul_lt_of_weightedCoeffNorm_max hr0 hI hJ p (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) hne
  calc ‖coeff I' f‖ * ‖coeff J' g‖ * r ^ (I'.degree + J'.degree) = weightedCoeffNorm r f I' * weightedCoeffNorm r g J' := by
        simp only [weightedCoeffNorm]; rw [pow_add]; ring
    _ ≤ weightedCoeffNorm r f I * weightedCoeffNorm r g J := mul_le_mul (hI.2.1 I') (hJ.2.1 J')
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) hI.1.le
    _ ≤ ‖coeff I f‖ * ‖coeff J g‖ := by
        simp only [weightedCoeffNorm]
        have h1 : r ^ I.degree ≤ 1 := pow_le_one₀ hr0.le hr.le
        have h2 : r ^ J.degree ≤ 1 := pow_le_one₀ hr0.le hr.le
        calc ‖coeff I f‖ * r ^ I.degree * (‖coeff J g‖ * r ^ J.degree)
            ≤ ‖coeff I f‖ * 1 * (‖coeff J g‖ * 1) := by gcongr
          _ = _ := by ring
    _ = ‖coeff (I + J) (f * g)‖ := by rw [heq, norm_mul]
    _ ≤ supNorm (f * g) := norm_coeff_le_supNorm (hasBoundedCoeffs_mul hf hg) _

theorem supNorm_mul {f g : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) :
    supNorm (f * g) = supNorm f * supNorm g := by
  apply le_antisymm (supNorm_mul_le hf hg)
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [supNorm_zero]
  have hgp := supNorm_pos hg hg0
  rw [← le_div_iff₀ hgp]
  apply supNorm_le (div_nonneg (supNorm_nonneg _) hgp.le)
  intro I
  rw [le_div_iff₀ hgp]
  rcases eq_or_lt_of_le (norm_nonneg (coeff I f)) with h | h
  · rw [← h, zero_mul]
    exact supNorm_nonneg _
  rw [mul_comm, ← le_div_iff₀ h]
  exact supNorm_le (div_nonneg (supNorm_nonneg _) h.le) fun J => by
    rw [le_div_iff₀ h, mul_comm]
    exact norm_coeff_mul_norm_coeff_le_supNorm_mul hf hg I J

theorem supNorm_pow {f : MvPowerSeries σ E} (hf : HasBoundedCoeffs f) (n : ℕ) : supNorm (f ^ n) = supNorm f ^ n := by
  induction n with
  | zero => simpa using supNorm_one
  | succ n ih => rw [pow_succ, supNorm_mul (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
