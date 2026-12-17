import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ReductionSetup
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeriesEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def IsNull {ι : Type*} (t : ι → P) : Prop := ∀ δ : ℝ, 0 < δ → {i | δ ≤ ‖t i‖}.Finite

lemma null_bounded {ι : Type*} {t : ι → P} (h : IsNull t) : ∃ A, 0 < A ∧ ∀ i, ‖t i‖ ≤ A := by
  classical
  set S := (h 1 one_pos).toFinset
  refine ⟨1 + ∑ i ∈ S, ‖t i‖, by positivity, fun i => ?_⟩
  by_cases hi : i ∈ S
  · have := Finset.single_le_sum (f := fun i => ‖t i‖) (fun j _ => norm_nonneg _) hi
    linarith
  · have h1 : ¬ (1 ≤ ‖t i‖) := by
      intro h'; exact hi ((Set.Finite.mem_toFinset _).2 h')
    have : 0 ≤ ∑ i ∈ S, ‖t i‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith [not_le.1 h1]

lemma null_mul_bounded {ι : Type*} {t s : ι → P} (h : IsNull t) {B : ℝ} (hs : ∀ i, ‖s i‖ ≤ B) :
    IsNull fun i => t i * s i := by
  intro δ hδ
  set B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  apply (h (δ / B') (div_pos hδ hB')).subset
  intro i hi
  simp only [Set.mem_ofPred_eq, norm_mul] at hi ⊢
  rw [div_le_iff₀ hB']
  calc δ ≤ ‖t i‖ * ‖s i‖ := hi
    _ ≤ ‖t i‖ * B' := mul_le_mul_of_nonneg_left ((hs i).trans (le_max_left _ _)) (norm_nonneg _)

lemma null_prod {ι κ : Type*} {f : ι → P} {g : κ → P} (hf : IsNull f) (hg : IsNull g) :
    IsNull fun x : ι × κ => f x.1 * g x.2 := by
  intro δ hδ
  obtain ⟨A, hA, hfA⟩ := null_bounded hf
  obtain ⟨B, hB, hgB⟩ := null_bounded hg
  apply ((hf (δ / B) (div_pos hδ hB)).prod (hg (δ / A) (div_pos hδ hA))).subset
  rintro ⟨i, j⟩ hij
  simp only [Set.mem_ofPred_eq, norm_mul] at hij
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  constructor
  · rw [div_le_iff₀ hB]
    exact hij.trans (mul_le_mul_of_nonneg_left (hgB j) (norm_nonneg _))
  · rw [div_le_iff₀ hA]
    calc δ ≤ ‖f i‖ * ‖g j‖ := hij
      _ ≤ A * ‖g j‖ := mul_le_mul_of_nonneg_right (hfA i) (norm_nonneg _)
      _ = ‖g j‖ * A := mul_comm _ _

lemma null_summable [CompleteSpace P] {ι : Type*} {t : ι → P} (h : IsNull t) : Summable t :=
  summable_of_finite_ge h

lemma norm_tsum_sub_sum_le [CompleteSpace P] {ι : Type*} {t : ι → P} (ht : Summable t)
    (S : Finset ι) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∉ S, ‖t i‖ ≤ c) :
    ‖∑' i, t i - ∑ i ∈ S, t i‖ ≤ c := by
  rw [← ht.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  exact norm_tsum_le_of_le hc fun x => h x.1 x.2

lemma tsum_mem_closed {ι : Type*} {N : Subfield P} (hN : IsClosed (N : Set P)) {t : ι → P}
    (h : ∀ i, t i ∈ N) : ∑' i, t i ∈ N := by
  classical
  by_cases hs : Summable t
  · exact hN.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s =>
      N.sum_mem fun i _ => h i)
  · rw [tsum_eq_zero_of_not_summable hs]; exact N.zero_mem

lemma tsum_mem_of_isClosed {ι : Type*} {C : Subring P} (hN : IsClosed (C : Set P)) {t : ι → P}
    (h : ∀ i, t i ∈ C) : ∑' i, t i ∈ C := by
  classical
  by_cases hs : Summable t
  · exact hN.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s =>
      C.sum_mem fun i _ => h i)
  · rw [tsum_eq_zero_of_not_summable hs]; exact C.zero_mem

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_mul {f g : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f * g) := by
  classical
  intro δ hδ
  have hfin := null_prod (f := fun I => coeff I f) (g := fun I => coeff I g) hf hg δ hδ
  apply (hfin.image fun x => x.1 + x.2).subset
  intro K hK
  simp only [Set.mem_ofPred_eq] at hK
  rw [coeff_mul] at hK
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, K), by simp⟩ : (Finset.HasAntidiagonal.antidiagonal K).Nonempty)
    (fun x => coeff x.1 f * coeff x.2 g)
  refine ⟨x, hle.trans' hK, ?_⟩
  simpa using (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)

lemma isRestricted_add {f g : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f + g) := by
  intro δ hδ
  apply ((hf δ hδ).union (hg δ hδ)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq, map_add] at hI
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_contra h
  push Not at h
  have := IsUltrametricDist.norm_add_le_max (coeff I f) (coeff I g)
  have : max ‖coeff I f‖ ‖coeff I g‖ < δ := max_lt h.1 h.2
  linarith

lemma isRestricted_neg {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (-f) := by
  intro δ hδ; simpa using hf δ hδ

lemma isRestricted_sub {f g : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f - g) := by
  rw [sub_eq_add_neg]; exact isRestricted_add hf (isRestricted_neg hg)

lemma isRestricted_smul (c : P) {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c • f) := by
  have := null_mul_bounded (t := fun I => coeff I f) (s := fun _ => c) hf (B := ‖c‖)
    (fun _ => le_rfl)
  intro δ hδ
  simpa [coeff_smul, mul_comm] using this δ hδ

lemma isRestricted_C (c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (C c : MvPowerSeries σ P) := by
  classical
  intro δ hδ
  apply (Set.finite_singleton (0 : σ →₀ ℕ)).subset
  intro I hI
  simp only [Set.mem_ofPred_eq, coeff_C] at hI
  split_ifs at hI with h
  · exact h
  · simp at hI; linarith

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
