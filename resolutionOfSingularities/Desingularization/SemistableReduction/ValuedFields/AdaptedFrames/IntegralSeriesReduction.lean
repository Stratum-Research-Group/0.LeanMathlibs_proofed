import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeriesEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsIntegralElement (f : MvPowerSeries (Fin m) P) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma exists_reduction_eq {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    ∃ q : MvPolynomial (Fin m) (residue P), ∀ I, q.coeff I = residueElement (coeff I f) := by
  classical
  refine ⟨∑ I ∈ (hf 1 one_pos).toFinset, MvPolynomial.monomial I (residueElement (coeff I f)), fun I => ?_⟩
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · refine (reduction_eq_zero_of_norm_lt (not_le.1 fun h' => h ?_)).symm
    exact (Set.Finite.mem_toFinset _).2 h'

noncomputable def reducedSeries (f : MvPowerSeries (Fin m) P) : MvPolynomial (Fin m) (residue P) :=
  by classical exact if h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f then (exists_reduction_eq h).choose else 0

lemma coeff_seriesReduction {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (I : Fin m →₀ ℕ) :
    (reducedSeries f).coeff I = residueElement (coeff I f) := by
  rw [reducedSeries, dif_pos hf]; exact (exists_reduction_eq hf).choose_spec I

lemma isIntegral_smul {c : P} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries (Fin m) P} (hf : IsIntegralElement f) : IsIntegralElement (c • f) := fun I => by
  rw [map_smul, smul_eq_mul, norm_mul]; nlinarith [norm_nonneg c, norm_nonneg (coeff I f), hf I]

lemma isIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (h : ∀ i ∈ s, IsIntegralElement (f i)) :
    IsIntegralElement (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi I

lemma isIntegral_iff_supNorm_le_one {f : MvPowerSeries (Fin m) P} (hf : IsBounded f) : IsIntegralElement f ↔ supNorm f ≤ 1 :=
  ⟨fun h => supNorm_le zero_le_one h, fun h I => (norm_coeff_le_supNorm hf I).trans h⟩

lemma seriesReduction_add {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hf1 : IsIntegralElement f)
    (hg1 : IsIntegralElement g) : reducedSeries (f + g) = reducedSeries f + reducedSeries g := by
  ext I
  rw [MvPolynomial.coeff_add_apply, coeff_seriesReduction (isRestricted_add hf hg), coeff_seriesReduction hf, coeff_seriesReduction hg, map_add,
    reduction_add (hf1 I) (hg1 I)]

lemma seriesReduction_smul {c : P} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hf1 : IsIntegralElement f) :
    reducedSeries (c • f) = MvPolynomial.C (residueElement c) * reducedSeries f := by
  ext I
  rw [MvPolynomial.coeff_C_mul, coeff_seriesReduction (isRestricted_smul c hf), coeff_seriesReduction hf, map_smul, smul_eq_mul,
    reduction_mul hc (hf1 I)]

lemma seriesReduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P)
    (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) (h1 : ∀ i ∈ s, IsIntegralElement (f i)) :
    reducedSeries (∑ i ∈ s, f i) = ∑ i ∈ s, reducedSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext I; rw [Finset.sum_empty, coeff_seriesReduction isRestricted_zero]; simp [reduction_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, seriesReduction_add (h a (Finset.mem_insert_self _ _))
      (isRestricted_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)) (h1 a (Finset.mem_insert_self _ _))
      (isIntegral_sum s f fun i hi => h1 i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))]

lemma seriesReduction_mul {f g : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) (hf1 : IsIntegralElement f)
    (hg1 : IsIntegralElement g) (hfg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f * g)) : reducedSeries (f * g) = reducedSeries f * reducedSeries g := by
  classical
  ext I
  have hq : ∀ q : (Fin m →₀ ℕ) × (Fin m →₀ ℕ), ‖coeff q.1 f * coeff q.2 g‖ ≤ 1 := fun q => by
    rw [norm_mul]
    nlinarith [norm_nonneg (coeff q.1 f), norm_nonneg (coeff q.2 g), hf1 q.1, hg1 q.2]
  rw [coeff_seriesReduction hfg, MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul, reduction_sum _ _ fun q _ => hq q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [reduction_mul (hf1 q.1) (hg1 q.2), coeff_seriesReduction hf, coeff_seriesReduction hg]

lemma seriesReduction_X (l : Fin m) : reducedSeries (X l : MvPowerSeries (Fin m) P) = MvPolynomial.X l := by
  classical
  have hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (X l : MvPowerSeries (Fin m) P) := by
    have := isRestricted_polynomial (P := P) (MvPolynomial.X l); simpa using this
  ext I
  rw [coeff_seriesReduction hr, MvPolynomial.coeff_X', coeff_X]
  by_cases h : I = Finsupp.single l 1
  · subst h; simp [reduction_one]
  · rw [if_neg h, if_neg (Ne.symm h), reduction_zero]

lemma seriesReduction_C (c : P) : reducedSeries (C c : MvPowerSeries (Fin m) P) = MvPolynomial.C (residueElement c) := by
  classical
  have hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (C c : MvPowerSeries (Fin m) P) := by
    have := isRestricted_polynomial (P := P) (MvPolynomial.C (σ := Fin m) c); simpa using this
  ext I
  rw [coeff_seriesReduction hr, MvPolynomial.coeff_C, coeff_C]
  by_cases h : I = 0
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), reduction_zero]

lemma seriesReduction_eq_zero_iff {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hf1 : IsIntegralElement f) :
    reducedSeries f = 0 ↔ ∀ I, ‖coeff I f‖ < 1 := by
  constructor
  · intro h I
    have := coeff_seriesReduction hf I
    rw [h, MvPolynomial.coeff_zero_apply, eq_comm, reduction_eq_zero_iff (hf1 I)] at this
    exact this
  · intro h; ext I; rw [coeff_seriesReduction hf, MvPolynomial.coeff_zero_apply]; exact reduction_eq_zero_of_norm_lt (h I)

lemma reduction_monomial {a : Fin m → P} (ha : ∀ l, ‖a l‖ ≤ 1) (I : Fin m →₀ ℕ) :
    residueElement (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) = ∏ l, residueElement (a l) ^ I l := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    reduction_prod _ _ fun l _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha l)]
  exact Finset.prod_congr rfl fun l _ => reduction_pow (ha l) _

lemma exists_gap {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ I, ‖coeff I f‖ < 1 → ‖coeff I f‖ ≤ ρ := by
  classical
  set T := ((hf (1 / 2) (by norm_num)).toFinset).filter fun I => ‖coeff I f‖ < 1
  rcases T.eq_empty_or_nonempty with hT | hT
  · refine ⟨1 / 2, by norm_num, by norm_num, fun I hI => ?_⟩
    by_contra h
    have : I ∈ T := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (not_le.1 h).le, hI⟩
    rw [hT] at this; exact absurd this (Finset.notMem_empty _)
  · obtain ⟨J, hJ, hmax⟩ := T.exists_max_image (fun I => ‖coeff I f‖) hT
    refine ⟨max (1 / 2) ‖coeff J f‖, le_max_of_le_left (by norm_num), max_lt (by norm_num) (Finset.mem_filter.1 hJ).2, fun I hI => ?_⟩
    by_cases h : 1 / 2 ≤ ‖coeff I f‖
    · exact (hmax I (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 h, hI⟩)).trans (le_max_right _ _)
    · exact (not_le.1 h).le.trans (le_max_left _ _)

variable [CompleteSpace P]

theorem reduction_eval {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hf1 : IsIntegralElement f) {a : Fin m → P}
    (ha : ∀ l, ‖a l‖ ≤ 1) : residueElement (evalAt a f) = MvPolynomial.eval (fun l => residueElement (a l)) (reducedSeries f) := by
  classical
  set S := (hf 1 one_pos).toFinset with hS
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_gap hf
  set t : (Fin m →₀ ℕ) → P := fun I => coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I with ht
  have hmono : ∀ I, ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I‖ ≤ 1 := fun I => by
    have := norm_monomial_le zero_le_one ha I; rwa [one_pow] at this
  have htle : ∀ I, ‖t I‖ ≤ 1 := fun I => by
    simp only [t, norm_mul]; nlinarith [norm_nonneg (coeff I f), norm_nonneg (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I), hf1 I, hmono I]
  set u : (Fin m →₀ ℕ) → P := fun I => if I ∈ S then t I else 0 with hu
  set w : (Fin m →₀ ℕ) → P := fun I => if I ∈ S then 0 else t I with hw
  have htuw : t = u + w := by ext I; simp only [u, w, Pi.add_apply]; split_ifs <;> simp
  have hsu : Summable u := summable_of_ne_finset_zero (s := S) fun I hI => by simp [u, hI]
  have hst : Summable t := summable_of_isRestricted hf ha
  have hsw : Summable w := by
    have : w = t - u := by rw [htuw]; ext I; simp
    rw [this]; exact hst.sub hsu
  have hev : evalAt a f = ∑ I ∈ S, t I + ∑' I, w I := by
    have e1 : evalAt a f = ∑' I, (u I + w I) := by
      rw [eval_eq_tsum]; exact tsum_congr fun I => by simp only [u, w, t]; split_ifs <;> simp
    rw [e1, hsu.tsum_add hsw, tsum_eq_sum (s := S) (fun I hI => by simp [u, hI])]
    congr 1; exact Finset.sum_congr rfl fun I hI => by simp [u, hI]
  have hwle : ‖∑' I, w I‖ ≤ ρ := by
    refine norm_tsum_le_of_le hρ0 fun I => ?_
    simp only [w]
    split_ifs with hI
    · rw [norm_zero]; exact hρ0
    · have hlt : ‖coeff I f‖ < 1 := by
        by_contra h; exact hI (by simp [S, not_lt.1 h])
      simp only [t, norm_mul]
      nlinarith [hρ I hlt, norm_nonneg (coeff I f), norm_nonneg (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I), hmono I]
  have hsumle : ‖∑ I ∈ S, t I‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => htle I
  have hevle : ‖evalAt a f‖ ≤ 1 :=
    (norm_eval_le ha f (hasBoundedCoeffs_of_isRestricted hf)).trans (supNorm_le zero_le_one hf1)
  have h1 : residueElement (evalAt a f) = residueElement (∑ I ∈ S, t I) := by
    rw [reduction_eq_iff hevle hsumle, hev, add_sub_cancel_left]; exact hwle.trans_lt hρ1
  have hterm : ∀ I, residueElement (t I) = (reducedSeries f).coeff I * ∏ l, residueElement (a l) ^ I l := fun I => by
    simp only [t]; rw [reduction_mul (hf1 I) (hmono I), coeff_seriesReduction hf, reduction_monomial ha]
  rw [h1, reduction_sum _ _ fun I _ => htle I, MvPolynomial.eval_eq', Finset.sum_congr rfl fun I _ => hterm I]
  symm
  apply Finset.sum_subset
  · intro I hI
    rw [MvPolynomial.mem_support_iff, coeff_seriesReduction hf, Ne, reduction_eq_zero_iff (hf1 I), not_lt] at hI
    simpa [S] using hI
  · intro I _ hI
    rw [MvPolynomial.notMem_support_iff] at hI
    rw [hI, zero_mul]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
