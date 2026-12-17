import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeierstrassDecomposition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomial_mem {σ : Type} (S : Subring P) (a : σ → P) (ha : ∀ ν, a ν ∈ S) (I : σ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I ∈ S := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod]
  exact S.prod_mem fun ν _ => S.pow_mem (ha ν) _

lemma norm_monomial_le_one {σ : Type} (a : σ → P) (ha : ∀ ν, ‖a ν‖ ≤ 1) (I : σ →₀ ℕ) :
    ‖Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I‖ ≤ 1 := by
  have h := norm_monomial_le zero_le_one ha I
  rwa [one_pow] at h

lemma summable_terms {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Summable fun I => coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I :=
  null_summable (null_mul_bounded hf (norm_monomial_le_one a ha))

lemma eval_mem {σ : Type} (S : Subring P) (hS : IsClosed (S : Set P)) (a : σ → P)
    (ha : ∀ ν, a ν ∈ S) (f : MvPowerSeries σ P) (hf : ∀ I, coeff I f ∈ S) : evalAt a f ∈ S := by
  rw [eval_eq_tsum]
  exact tsum_mem_of_isClosed hS fun I => S.mul_mem (hf I) (monomial_mem S a ha I)

lemma eval_sum {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1) {ι : Type*}
    (s : Finset ι) (F : ι → MvPowerSeries σ P) (hF : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (F i)) :
    evalAt a (∑ i ∈ s, F i) = ∑ i ∈ s, evalAt a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_eq_tsum]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_add ha (hF i) (isRestricted_sum s F fun j _ => hF j), ih]

lemma norm_truncation_le {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) {δ : ℝ} (hδ : 0 < δ) :
    ‖evalAt a f - ∑ I ∈ (hf δ hδ).toFinset, coeff I f * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I‖ ≤ δ := by
  rw [eval_eq_tsum]
  refine norm_tsum_sub_sum_le (summable_terms ha hf) _ hδ.le fun I hI => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomial_le_one a ha I)).trans hI.le

lemma monomial_append {r t : ℕ} (a₀ : Fin r → P) (v : Fin t → P) (I : Fin r →₀ ℕ) (l : Fin t) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (Fin.append a₀ v) (I.mapDomain (Fin.castAdd t) + Finsupp.single (Fin.natAdd r l) 1) =
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a₀ I * v l := by
  classical
  rw [monomial_add, monomial_single, pow_one, Fin.append_right, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Fin.append_left]

lemma coeff_sum_monomial {σ ι : Type*} (s : Finset ι) (β : ι → σ →₀ ℕ) (c : ι → P) (E : Subfield P)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i ∈ s, c i ∈ E ∧ ‖c i‖ ≤ B) (α : σ →₀ ℕ) :
    (∑ i ∈ s, MvPolynomial.monomial (β i) (c i)).coeff α ∈ E ∧
      ‖(∑ i ∈ s, MvPolynomial.monomial (β i) (c i)).coeff α‖ ≤ B := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  refine ⟨E.sum_mem fun i hi => ?_,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i hi => ?_⟩
  · split_ifs
    · exact (hc i hi).1
    · exact E.zero_mem
  · split_ifs
    · exact (hc i hi).2
    · simpa using hB

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.WeierstrassAffine
