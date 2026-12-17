import Desingularization.LogResolution.AdditivePolynomials.SubstitutionCoefficientApprox
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

lemma exists_uniform_bound_lt_one_of_tendsto_zero {f : ℕ → ℝ} (hlt : ∀ n, f n < 1)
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

lemma exists_uniform_bound_lt_one_fin {t : ℕ} (f : Fin t → ℝ) (h : ∀ l, f l < 1) :
    ∃ ε, 0 ≤ ε ∧ ε < 1 ∧ ∀ l, f l ≤ ε := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨0, le_rfl, one_pos, fun l => l.elim0⟩
  · obtain ⟨l0, -, hl0⟩ := (Finset.univ : Finset (Fin t)).exists_max_image f
      ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    exact ⟨max (f l0) 0, le_max_right _ _, max_lt (h l0) one_pos,
      fun l => le_max_of_le_left (hl0 l (Finset.mem_univ _))⟩

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma hasBoundedCoeffs_of_isRestricted {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  obtain ⟨A, -, hA⟩ := exists_pos_norm_le_of_tendsToZeroCofinite (t := fun I => coeff I f) hf
  exact ⟨A, hA⟩

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ E) := by
  intro δ hδ
  convert Set.finite_empty using 1
  ext I
  simp
  linarith

lemma isRestricted_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ E)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i)) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestricted_zero
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact isRestricted_add (h b (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [CompleteSpace E] {q : σ → Polynomial E} (hq : ∀ ν, CoeffsNormLeOne (q ν))
include hq

lemma substPolynomialsCoeff_zero (m : ℕ) : substPolynomialsCoeff q (0 : MvPowerSeries σ E) m = 0 := by simp [substPolynomialsCoeff]

lemma substPolynomialsCoeff_sum {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ E)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (F i)) (m : ℕ) :
    substPolynomialsCoeff q (∑ i ∈ s, F i) m = ∑ i ∈ s, substPolynomialsCoeff q (F i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using substPolynomialsCoeff_zero hq m
  | insert b s hb ih =>
    have hs := isRestricted_sum s F fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      substPolynomialsCoeff_add hq (h b (Finset.mem_insert_self _ _)) hs,
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end

end Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction
