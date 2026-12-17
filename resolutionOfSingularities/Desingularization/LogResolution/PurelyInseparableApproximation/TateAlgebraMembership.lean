import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.AdditivePolynomials.RestrictedSeriesUniformBound
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma nonneg_of_memTateAlgebra {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : 0 ≤ ρ := by
  obtain ⟨c, -, hc, -⟩ := h
  exact (norm_nonneg _).trans (hc 0).2

lemma memTateAlgebra_mono {ρ ρ' : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) (hρ : ρ ≤ ρ') : MemTateAlgebra K' w ρ' y := by
  obtain ⟨c, hr, hc, he⟩ := h
  exact ⟨c, hr, fun I => ⟨(hc I).1, (hc I).2.trans hρ⟩, he⟩

lemma memTateAlgebra_zero_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : MemTateAlgebra K' w ρ 0 :=
  ⟨0, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero, fun I => by simp [K'.zero_mem, hρ], Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero _⟩

lemma memTateAlgebra_norm_of_mem {c : E} (hc : c ∈ K') : MemTateAlgebra K' w ‖c‖ c := by
  classical
  refine ⟨C c, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C c, fun I => ?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C _ _⟩
  rw [coeff_C]; split_ifs
  · exact ⟨hc, le_rfl⟩
  · exact ⟨K'.zero_mem, by simp⟩

lemma memTateAlgebra_variable (i : Fin m) : MemTateAlgebra K' w 1 (w i) := by
  classical
  refine ⟨X i, ?_, fun I => ?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X _ _⟩
  · intro δ hδ
    apply (Set.finite_singleton (Finsupp.single i 1)).subset
    intro I hI
    simp only [Set.mem_setOf_eq] at hI
    rw [coeff_X] at hI
    split_ifs at hI with h
    · exact h
    · simp at hI; linarith
  · rw [coeff_X]; split_ifs
    · exact ⟨K'.one_mem, by simp⟩
    · exact ⟨K'.zero_mem, by simp⟩

variable (hw : ∀ i, ‖w i‖ ≤ 1)
include hw

lemma memTateAlgebra_add_max {ρ ρ' : ℝ} {y y' : E} (h : MemTateAlgebra K' w ρ y) (h' : MemTateAlgebra K' w ρ' y') :
    MemTateAlgebra K' w (max ρ ρ') (y + y') := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  obtain ⟨c', hr', hc', rfl⟩ := h'
  refine ⟨c + c', isRestricted_add hr hr', fun I => ⟨?_, ?_⟩, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hw hr hr'⟩
  · rw [map_add]; exact K'.add_mem (hc I).1 (hc' I).1
  · rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hc I).2 (hc' I).2)

lemma memTateAlgebra_neg_radius {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : MemTateAlgebra K' w ρ (-y) := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  refine ⟨0 - c, isRestricted_sub Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero hr, fun I => ⟨?_, ?_⟩, ?_⟩
  · rw [map_sub, map_zero, zero_sub]; exact K'.neg_mem (hc I).1
  · rw [map_sub, map_zero, zero_sub, norm_neg]; exact (hc I).2
  · rw [Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hw Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_zero hr, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero, zero_sub]

lemma memTateAlgebra_mul_radius {ρ ρ' : ℝ} {y y' : E} (h : MemTateAlgebra K' w ρ y) (h' : MemTateAlgebra K' w ρ' y') :
    MemTateAlgebra K' w (ρ * ρ') (y * y') := by
  classical
  have h0 := nonneg_of_memTateAlgebra h
  have h0' := nonneg_of_memTateAlgebra h'
  obtain ⟨c, hr, hc, rfl⟩ := h
  obtain ⟨c', hr', hc', rfl⟩ := h'
  refine ⟨c * c', isRestricted_mul hr hr', fun I => ⟨?_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le h0 h0' (fun I => (hc I).2)
    (fun I => (hc' I).2) I⟩, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_mul hw hr hr'⟩
  rw [coeff_mul]; exact K'.sum_mem fun x _ => K'.mul_mem (hc _).1 (hc' _).1

lemma memTateAlgebra_const_mul {a : E} (ha : a ∈ K') {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) :
    MemTateAlgebra K' w (‖a‖ * ρ) (a * y) :=
  memTateAlgebra_mul_radius hw (memTateAlgebra_norm_of_mem ha) h

lemma memTateAlgebra_sum_radius {ι : Type*} (s : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ι → E)
    (h : ∀ i ∈ s, MemTateAlgebra K' w ρ (f i)) : MemTateAlgebra K' w ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using memTateAlgebra_zero_of_nonneg hρ
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    simpa using memTateAlgebra_add_max hw (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_le_of_memTateAlgebra {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : ‖y‖ ≤ ρ := by
  have h0 := nonneg_of_memTateAlgebra h
  obtain ⟨c, hr, hc, rfl⟩ := h
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hw c (hasBoundedCoeffs_of_isRestricted hr)).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le h0 fun I => (hc I).2)

omit hw in
lemma monomialEval_mem (S : Subring E) (hwS : ∀ i, w i ∈ S) (I : Fin m →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w I ∈ S := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact S.prod_mem fun i _ => S.pow_mem (hwS i) _

omit hw in
lemma mem_of_memTateAlgebra (S : Subring E) (hS : IsClosed (S : Set E)) (hK : ∀ x ∈ K', x ∈ S)
    (hwS : ∀ i, w i ∈ S) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : y ∈ S := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  exact tsum_mem_subring_of_isClosed hS fun I => S.mul_mem (hK _ (hc I).1) (monomialEval_mem S hwS I)

end

end Desingularization.LogResolution.DeckTransformations.TateSubring
