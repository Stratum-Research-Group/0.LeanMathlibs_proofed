import Desingularization.LogResolution.AdditivePolynomials.MonomialBasisApproximation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomialEval_mem {σ : Type} (S : Subring P) (a : σ → P) (ha : ∀ ν, a ν ∈ S) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I ∈ S := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]
  exact S.prod_mem fun ν _ => S.pow_mem (ha ν) _

lemma norm_monomialEval_le_one {σ : Type} (a : σ → P) (ha : ∀ ν, ‖a ν‖ ≤ 1) (I : σ →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ 1 := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree zero_le_one ha I
  rwa [one_pow] at h

lemma summable_coeff_mul_monomialEval {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Summable fun I => coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I :=
  summable_of_tendsToZeroCofinite (tendsToZeroCofinite_mul_of_norm_le hf (norm_monomialEval_le_one a ha))

lemma evalTsum_mem {σ : Type} (S : Subring P) (hS : IsClosed (S : Set P)) (a : σ → P)
    (ha : ∀ ν, a ν ∈ S) (f : MvPowerSeries σ P) (hf : ∀ I, coeff I f ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum a f ∈ S := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  exact tsum_mem_subring_of_isClosed hS fun I => S.mul_mem (hf I) (monomialEval_mem S a ha I)

lemma evalTsum_sum {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1) {ι : Type*}
    (s : Finset ι) (F : ι → MvPowerSeries σ P) (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (∑ i ∈ s, F i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add ha (hF i) (isRestricted_sum s F fun j _ => hF j), ih]

lemma norm_evalTsum_sub_finset_sum_le {σ : Type} [CompleteSpace P] {a : σ → P} (ha : ∀ ν, ‖a ν‖ ≤ 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {δ : ℝ} (hδ : 0 < δ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - ∑ I ∈ (hf δ hδ).toFinset, coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ δ := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine norm_tsum_sub_sum_le (summable_coeff_mul_monomialEval ha hf) _ hδ.le fun I hI => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one a ha I)).trans hI.le

lemma monomialEval_append {r t : ℕ} (a₀ : Fin r → P) (v : Fin t → P) (I : Fin r →₀ ℕ) (l : Fin t) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (Fin.append a₀ v) (I.mapDomain (Fin.castAdd t) + Finsupp.single (Fin.natAdd r l) 1) =
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a₀ I * v l := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, pow_one, Fin.append_right, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Fin.append_left]

lemma coeff_sum_monomial_mem_and_norm_le {σ ι : Type*} (s : Finset ι) (β : ι → σ →₀ ℕ) (c : ι → P) (E : Subfield P)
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

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
