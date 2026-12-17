import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MonomialEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

lemma exists_real_bound {f : ℕ → ℝ} (hlt : ∀ n, f n < 1)
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) : ∃ β, 0 ≤ β ∧ β < 1 ∧ ∀ n, f n ≤ β := by
  obtain ⟨N0, hN0⟩ :=
    Filter.eventually_atTop.mp (hf.eventually_lt_const (by norm_num : (0:ℝ) < 1 / 2))
  obtain ⟨i, -, hi⟩ := (Finset.range (N0 + 1)).exists_max_image f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨max (f i) (1 / 2), le_max_of_le_right (by norm_num),
    max_lt (hlt i) (by norm_num), fun n => ?_⟩
  by_cases hn : n < N0 + 1
  · exact le_max_of_le_left (hi n (Finset.mem_range.mpr hn))
  · exact le_max_of_le_right (hN0 n (by omega)).le

lemma exists_max_of_finite {t : ℕ} (f : Fin t → ℝ) (h : ∀ l, f l < 1) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ l, f l ≤ ε := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨0, le_rfl, one_pos, fun l => l.elim0⟩
  · obtain ⟨l0, -, hl0⟩ := (Finset.univ : Finset (Fin t)).exists_max_image f
      ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    exact ⟨max (f l0) 0, le_max_right _ _, max_lt (h l0) one_pos,
      fun l => le_max_of_le_left (hl0 l (Finset.mem_univ _))⟩

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma isBounded_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : IsBounded f := by
  obtain ⟨A, -, hA⟩ := null_bounded (t := fun I => coeff I f) hf
  exact ⟨A, hA⟩

lemma isRestricted_zero : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (0 : MvPowerSeries σ E) := by
  intro δ hδ
  convert Set.finite_empty using 1
  ext I
  simp
  linarith

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ E)
    (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (F i)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact isRestricted_add (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [CompleteSpace E] {q : σ → Polynomial E} (hq : ∀ ν, BoundedDegreePolynomials (q ν))
include hq

lemma map_zero_apply (m : ℕ) : evaluationMapRestrict q (0 : MvPowerSeries σ E) m = 0 := by
  simp [evaluationMapRestrict]

lemma map_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ E)
    (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (F i)) (m : ℕ) :
    evaluationMapRestrict q (∑ i ∈ s, F i) m = ∑ i ∈ s, evaluationMapRestrict q (F i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using map_zero_apply hq m
  | insert b s hb ih =>
    have hs := isRestricted_sum s F fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      map_add hq (h b (Finset.mem_insert_self _ _)) hs,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation
