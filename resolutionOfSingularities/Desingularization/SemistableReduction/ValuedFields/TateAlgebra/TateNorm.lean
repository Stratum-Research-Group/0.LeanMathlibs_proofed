import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AffineReductionProperties
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeriesBounds
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {K' : Subfield E}
  {m : ℕ} {w : Fin m → E}

lemma tateNorm_nonneg {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : 0 ≤ ρ := by
  obtain ⟨c, -, hc, -⟩ := h
  exact (norm_nonneg _).trans (hc 0).2

lemma tateNorm_mono {ρ ρ' : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) (hρ : ρ ≤ ρ') : MemTateAlgebra K' w ρ' y := by
  obtain ⟨c, hr, hc, he⟩ := h
  exact ⟨c, hr, fun I => ⟨(hc I).1, (hc I).2.trans hρ⟩, he⟩

lemma zero_mem_tateAlgebra {ρ : ℝ} (hρ : 0 ≤ ρ) : MemTateAlgebra K' w ρ 0 :=
  ⟨0, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero, fun I => by simp [K'.zero_mem, hρ], eval_zero _⟩

lemma C_mem_tateAlgebra {c : E} (hc : c ∈ K') : MemTateAlgebra K' w ‖c‖ c := by
  classical
  refine ⟨C c, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C c, fun I => ?_, eval_C _ _⟩
  rw [coeff_C]; split_ifs
  · exact ⟨hc, le_rfl⟩
  · exact ⟨K'.zero_mem, by simp⟩

lemma X_mem_tateAlgebra (i : Fin m) : MemTateAlgebra K' w 1 (w i) := by
  classical
  refine ⟨X i, ?_, fun I => ?_, eval_X _ _⟩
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

lemma tateNorm_add {ρ ρ' : ℝ} {y y' : E} (h : MemTateAlgebra K' w ρ y) (h' : MemTateAlgebra K' w ρ' y') :
    MemTateAlgebra K' w (max ρ ρ') (y + y') := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  obtain ⟨c', hr', hc', rfl⟩ := h'
  refine ⟨c + c', isRestricted_add hr hr', fun I => ⟨?_, ?_⟩, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_add hw hr hr'⟩
  · rw [_root_.map_add]; exact K'.add_mem (hc I).1 (hc' I).1
  · rw [_root_.map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hc I).2 (hc' I).2)

lemma tateNorm_neg {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : MemTateAlgebra K' w ρ (-y) := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  refine ⟨0 - c, isRestricted_sub Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero hr, fun I => ⟨?_, ?_⟩, ?_⟩
  · rw [_root_.map_sub, _root_.map_zero, zero_sub]; exact K'.neg_mem (hc I).1
  · rw [_root_.map_sub, _root_.map_zero, zero_sub, norm_neg]; exact (hc I).2
  · rw [Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub hw Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero hr, eval_zero, zero_sub]

lemma tateNorm_mul {ρ ρ' : ℝ} {y y' : E} (h : MemTateAlgebra K' w ρ y) (h' : MemTateAlgebra K' w ρ' y') :
    MemTateAlgebra K' w (ρ * ρ') (y * y') := by
  classical
  have h0 := tateNorm_nonneg h
  have h0' := tateNorm_nonneg h'
  obtain ⟨c, hr, hc, rfl⟩ := h
  obtain ⟨c', hr', hc', rfl⟩ := h'
  refine ⟨c * c', isRestricted_mul hr hr', fun I => ⟨?_, norm_coeff_mul_le h0 h0' (fun I => (hc I).2)
    (fun I => (hc' I).2) I⟩, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_mul hw hr hr'⟩
  rw [coeff_mul]; exact K'.sum_mem fun x _ => K'.mul_mem (hc _).1 (hc' _).1

lemma tateNorm_const_mul {a : E} (ha : a ∈ K') {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) :
    MemTateAlgebra K' w (‖a‖ * ρ) (a * y) :=
  tateNorm_mul hw (C_mem_tateAlgebra ha) h

lemma sum_mem_tateAlgebra {ι : Type*} (s : Finset ι) {ρ : ℝ} (hρ : 0 ≤ ρ) (f : ι → E)
    (h : ∀ i ∈ s, MemTateAlgebra K' w ρ (f i)) : MemTateAlgebra K' w ρ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_tateAlgebra hρ
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    simpa using tateNorm_add hw (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma tateNorm_le_norm {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : ‖y‖ ≤ ρ := by
  have h0 := tateNorm_nonneg h
  obtain ⟨c, hr, hc, rfl⟩ := h
  exact (norm_eval_le hw c (isBounded_of_isRestricted hr)).trans (supNorm_le h0 fun I => (hc I).2)

omit hw in
lemma monomial_mem (S : Subring E) (hwS : ∀ i, w i ∈ S) (I : Fin m →₀ ℕ) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial w I ∈ S := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
  exact S.prod_mem fun i _ => S.pow_mem (hwS i) _

omit hw in
lemma tateNorm_mem (S : Subring E) (hS : IsClosed (S : Set E)) (hK : ∀ x ∈ K', x ∈ S)
    (hwS : ∀ i, w i ∈ S) {ρ : ℝ} {y : E} (h : MemTateAlgebra K' w ρ y) : y ∈ S := by
  obtain ⟨c, hr, hc, rfl⟩ := h
  rw [eval_eq_tsum]
  exact tsum_mem_of_isClosed hS fun I => S.mul_mem (hK _ (hc I).1) (monomial_mem S hwS I)

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidLattice
