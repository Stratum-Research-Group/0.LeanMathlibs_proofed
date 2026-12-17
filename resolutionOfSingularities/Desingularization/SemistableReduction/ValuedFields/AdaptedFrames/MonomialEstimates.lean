import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.HullPoints
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {σ τ : Type} {P : Type u} [NormedField P]

lemma monomial_eq_zero {a : σ → P} {K : σ →₀ ℕ} {s : σ} (hs : s ∈ K.support) (ha : a s = 0) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K = 0 := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  exact Finset.prod_eq_zero hs (by rw [ha]; exact zero_pow (Finsupp.mem_support_iff.1 hs))

lemma monomial_mapDomain {ι : τ → σ} (a : σ → P) (J : τ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a (Finsupp.mapDomain ι J) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (a ∘ ι) J := by
  classical
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rfl

lemma monomial_zero_point (K : σ →₀ ℕ) (hK : K ≠ 0) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : σ → P) K = 0 := by
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 hK
  exact monomial_eq_zero (s := s) (Finsupp.mem_support_iff.2 (by simpa using hs)) rfl

lemma eval_zero_point (f : MvPowerSeries σ P) : evalAt (0 : σ → P) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0 (fun K hK => by rw [monomial_zero_point K hK, mul_zero]), monomial_zero,
    mul_one, coeff_zero_eq_constantCoeff_apply]

lemma eval_extend {ι : τ → σ} (hι : Function.Injective ι) (a : σ → P)
    (ha : ∀ s, s ∉ Set.range ι → a s = 0) (f : MvPowerSeries σ P) :
    evalAt a f = evalAt (a ∘ ι) (show MvPowerSeries τ P from fun J => coeff (Finsupp.mapDomain ι J) f) := by
  classical
  rw [eval_eq_tsum, eval_eq_tsum]
  have hsupp : Function.support (fun K => coeff K f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a K) ⊆
      Set.range (Finsupp.mapDomain ι) := by
    intro K hK
    by_contra hn
    apply hK
    have : ¬ (K.support : Set σ) ⊆ Set.range ι := fun hsub =>
      hn ⟨Finsupp.comapDomain ι K hι.injOn, Finsupp.mapDomain_comapDomain ι hι K hsub⟩
    obtain ⟨s, hs, hsr⟩ := Set.not_subset.1 this
    simp only [monomial_eq_zero hs (ha s hsr), mul_zero]
  rw [← (Finsupp.mapDomain_injective hι).tsum_eq hsupp]
  refine tsum_congr fun J => ?_
  rw [monomial_mapDomain]
  rfl

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestriction_add {f g : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f + g) := by
  intro ε hε
  apply ((hf ε hε).union (hg ε hε)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq, Set.mem_union, map_add] at hI ⊢
  by_contra hn
  push Not at hn
  have := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  exact absurd (hI.trans this) (not_le.2 (max_lt hn.1 hn.2))

lemma isRestriction_smul (c : P) {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c • f) := by
  intro ε hε
  by_cases hc : c = 0
  · convert Set.finite_empty using 1
    ext I; simp [hc, hε]
  apply (hf (ε / ‖c‖) (div_pos hε (norm_pos_iff.2 hc))).subset
  intro I hI
  simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, norm_mul] at hI ⊢
  rw [div_le_iff₀' (norm_pos_iff.2 hc)]; exact hI

lemma isRestriction_zero : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (0 : MvPowerSeries σ P) := by
  intro ε hε; convert Set.finite_empty using 1; ext I; simp [hε]

lemma isRestriction_sum {ι : Type*} (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P)
    (hf : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ i ∈ s, c i • f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestriction_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isRestriction_add (isRestriction_smul _ (hf a (Finset.mem_insert_self _ _)))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end
section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_prod_sub_le {ι : Type*} (s : Finset ι) (x y : ι → P) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (hxy : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hδ]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i =
        x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hx a)).trans ih
    · rw [norm_mul, norm_prod]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hy i)).trans (hxy a)

lemma norm_pow_sub_le {x y : P} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ δ) : ‖x ^ n - y ^ n‖ ≤ δ := by
  have := norm_prod_sub_le (Finset.range n) (fun _ => x) (fun _ => y) hδ (fun _ => hx) (fun _ => hy)
    (fun _ => hxy)
  simpa using this

lemma norm_monomial_sub_le {a b : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hab : ∀ m, ‖a m - b m‖ ≤ δ) (I : σ →₀ ℕ) : ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I - Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial b I‖ ≤ δ := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, Finsupp.prod]
  exact norm_prod_sub_le _ _ _ hδ (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i))
    (fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i))
    (fun i => norm_pow_sub_le _ hδ (ha i) (hb i) (hab i))

variable [CompleteSpace P]

lemma eval_sum_smul {ι : Type*} (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P)
    {a : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) (hf : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f i)) :
    evalAt a (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i * evalAt a (f i) := by
  have hs : ∀ i ∈ s, Summable fun I => c i * coeff I (f i) * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I := fun i hi => by
    simpa only [mul_assoc] using (summable_restrict ha (hf i hi)).mul_left (c i)
  simp only [eval_eq_tsum, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  rw [Summable.tsum_finsetSum hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]; simp only [mul_assoc]

lemma norm_eval_sub_point_le {a b : σ → P} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hab : ∀ m, ‖a m - b m‖ ≤ δ) {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    ‖evalAt a f - evalAt b f‖ ≤ supNorm f * δ := by
  rw [eval_eq_tsum, eval_eq_tsum, ← (summable_restrict ha hf).tsum_sub (summable_restrict hb hf)]
  refine norm_tsum_le_of_le (mul_nonneg (supNorm_nonneg _) hδ) fun I => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (norm_coeff_le_supNorm (isBounded_of_restrict hf) I) (norm_monomial_sub_le ha hb hδ hab I) (norm_nonneg _)
    (supNorm_nonneg _)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
