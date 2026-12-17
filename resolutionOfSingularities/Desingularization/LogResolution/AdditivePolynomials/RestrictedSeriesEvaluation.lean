import Desingularization.LogResolution.AdditivePolynomials.NormResidueField
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.GenericExpansion

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries (Fin m) P) := fun ε hε => by
  convert Set.finite_empty using 1; ext I; simp [not_le.2 hε]

lemma isRestricted_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) := fun ε hε => by
  refine ((hf ε hε).union (hg ε hε)).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_add] at hI ⊢
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h
  exact absurd hI (not_le.2 ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.1 h.2)))

lemma isRestricted_smul (c : P) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact isRestricted_zero
  intro ε hε
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine (hf (ε / ‖c‖) (div_pos hε hc')).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, norm_mul] at hI ⊢
  rw [div_le_iff₀ hc']; linarith [mul_comm ‖c‖ ‖coeff I f‖]

lemma isRestricted_neg {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (-f) := by
  have := isRestricted_smul (-1 : P) hf; simpa using this

lemma isRestricted_sub {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (f - g) := by rw [sub_eq_add_neg]; exact isRestricted_add hf (isRestricted_neg hg)

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isRestricted_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestricted_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isRestricted_coe_mvPolynomial (q : MvPolynomial (Fin m) P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (q : MvPowerSeries (Fin m) P) := fun ε hε => by
  refine (q.support.finite_toSet).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, MvPolynomial.coeff_coe] at hI
  simp only [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at hI; linarith

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ I ∈ (hf 1 one_pos).toFinset, ‖coeff I f‖ ≤ C :=
    ⟨∑ I ∈ (hf 1 one_pos).toFinset, ‖coeff I f‖, fun I hI =>
      Finset.single_le_sum (f := fun I => ‖coeff I f‖) (fun _ _ => norm_nonneg _) hI⟩
  refine ⟨max C 1, fun I => ?_⟩
  by_cases hI : 1 ≤ ‖coeff I f‖
  · exact (hC I (by simpa using hI)).trans (le_max_left _ _)
  · exact (le_of_lt (not_le.1 hI)).trans (le_max_right _ _)

lemma exists_norm_coeff_eq_supNorm {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hne : f ≠ 0) :
    ∃ I, ‖coeff I f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, coeff J f ≠ 0 := by
    by_contra h; push Not at h; exact hne (MvPowerSeries.ext fun J => by simpa using h J)
  have hpos : 0 < ‖coeff J f‖ := norm_pos_iff.2 hJ
  set S := (hf _ hpos).toFinset
  have hJS : J ∈ S := by simp [S]
  obtain ⟨I, hI, hmax⟩ := S.exists_max_image (fun I => ‖coeff I f‖) ⟨J, hJS⟩
  refine ⟨I, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hf) I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun K => ?_)⟩
  by_cases hK : K ∈ S
  · exact hmax K hK
  · have : ‖coeff K f‖ < ‖coeff J f‖ := by simpa [S] using hK
    exact this.le.trans (hmax J hJS)

variable [CompleteSpace P]

lemma summable_coeff_mul_monomialEval {f : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : Summable fun I => coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm
  intro ε hε
  refine (hf ε hε).subset fun I hI => ?_
  simp only [Set.mem_ofPred_eq, norm_mul] at hI ⊢
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha I
  rw [one_pow] at this
  nlinarith [norm_nonneg (coeff I f), norm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I)]

lemma evalTsum_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.evalTsum a (f + g) = Desingularization.NonarchimedeanAnalysis.evalTsum a f + Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_add, add_mul]
  exact (summable_coeff_mul_monomialEval hf ha).tsum_add (summable_coeff_mul_monomialEval hg ha)

lemma evalTsum_smul (c : P) {f : MvPowerSeries (Fin m) P} {a : Fin m → P} :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (c • f) = c * Desingularization.NonarchimedeanAnalysis.evalTsum a f := by
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, map_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

lemma evalTsum_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f i)) {a : Fin m → P} (ha : ∀ l, ‖a l‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, evalTsum_add (h b (Finset.mem_insert_self _ _))
      (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)) ha,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma evalTsum_sum_smul {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries (Fin m) P)
    (h : ∀ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f s)) {a : Fin m → P} (ha : ∀ l, ‖a l‖ ≤ 1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ s, c s • f s) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum a (f s) := by
  rw [evalTsum_sum _ _ (fun s _ => isRestricted_smul _ (h s)) ha]
  simp only [evalTsum_smul]

lemma evalTsum_sub {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.evalTsum a (f - g) = Desingularization.NonarchimedeanAnalysis.evalTsum a f - Desingularization.NonarchimedeanAnalysis.evalTsum a g := by
  have h := evalTsum_add hf (isRestricted_neg hg) ha
  rw [← sub_eq_add_neg] at h
  rw [h, sub_eq_add_neg]
  congr 1
  have := evalTsum_smul (-1 : P) (f := g) (a := a)
  simpa using this

end

section
variable {m : ℕ} {P : Type u} [NormedField P]

lemma evalTsum_zero_eq_constantCoeff (f : MvPowerSeries (Fin m) P) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin m → P) f = constantCoeff f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : Fin m → P) I = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hl) (by simp [hl])
    rw [this, mul_zero]

end

end Desingularization.LogResolution.AnalyticFrames.GenericExpansion
