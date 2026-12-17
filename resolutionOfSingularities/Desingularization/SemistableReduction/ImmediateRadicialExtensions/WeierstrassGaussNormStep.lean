import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassReduction
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma weightedCoeffSize_zero_left (n : ℕ) : weightedCoeffSize v θ ρ 0 n = 0 := by
  show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ 0) n = 0
  rw [map_zero, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_zero]

lemma gaussNorm_zero : gaussNorm v θ ρ (0 : K) = 0 :=
  le_antisymm (gaussNorm_le_of_forall_le fun n => (weightedCoeffSize_zero_left n).le) (by positivity)

lemma weightedCoeffSize_sub_le (g h : K) (n : ℕ) : weightedCoeffSize v θ ρ (g - h) n ≤ max (weightedCoeffSize v θ ρ g n) (weightedCoeffSize v θ ρ h n) := by
  show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (g - h)) n ≤ _
  rw [map_sub]; exact Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_sub_le _ _ _

lemma weightedCoeffSize_add_le (g h : K) (n : ℕ) : weightedCoeffSize v θ ρ (g + h) n ≤ max (weightedCoeffSize v θ ρ g n) (weightedCoeffSize v θ ρ h n) := by
  show Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (g + h)) n ≤ _
  rw [map_add]; exact Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm_add_le _ _ _

lemma weightedCoeffSize_le_max_sub (g h : K) (n : ℕ) : weightedCoeffSize v θ ρ h n ≤ max (weightedCoeffSize v θ ρ g n) (weightedCoeffSize v θ ρ (g - h) n) := by
  have e : h = g - (g - h) := by ring
  conv_lhs => rw [e]
  exact weightedCoeffSize_sub_le _ _ _

lemma exists_mul_gaussNorm_sub_le_max_or_isIndexZero {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : IsConvergentStableFamily v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) (hq : 0 < q) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ1 : ϑ < 1)
    (hE : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    (hmin : ∀ g ∈ A, ∀ j, 0 < j → j < q → ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j)
    {g : K} (hg : g ∈ A) :
    ∃ x ∈ A, gaussNorm v θ ρ (W * x) ≤ gaussNorm v θ ρ g ∧
      (gaussNorm v θ ρ (g - W * x) ≤ max (max c ϑ) (1 / 2) * gaussNorm v θ ρ g ∨ IsIndexZero v θ ρ (g - W * x)) := by
  set c1 := max (max c ϑ) (1 / 2 : ℝ≥0) with hc1
  have hc1le : c1 ≤ 1 := max_le (max_le hS.lt.le hϑ1.le) (by norm_num)
  have hcc : c ≤ c1 := le_max_of_le_left (le_max_left _ _)
  have hϑc : ϑ ≤ c1 := le_max_of_le_left (le_max_right _ _)
  have hc1pos : 0 < c1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  by_cases hg0 : g = 0
  · refine ⟨0, A.zero_mem, ?_, Or.inl ?_⟩ <;> simp [hg0, gaussNorm_zero]
  have hB : ∀ n, weightedCoeffSize v θ ρ g n ≤ gaussNorm v θ ρ g := weightedCoeffSize_le_gaussNorm hS hg
  have hvg : 0 < v g := by rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact hg0
  have hBpos : 0 < gaussNorm v θ ρ g := lt_of_lt_of_le (by rw [weightedCoeffSize_zero hS]; exact hvg) (hB 0)
  have hcB : c * gaussNorm v θ ρ g ≤ c1 * gaussNorm v θ ρ g := mul_le_mul_of_nonneg_right hcc (by positivity)
  have hϑB : ϑ * gaussNorm v θ ρ g ≤ c1 * gaussNorm v θ ρ g := mul_le_mul_of_nonneg_right hϑc (by positivity)
  have hc1B : c1 * gaussNorm v θ ρ g ≤ gaussNorm v θ ρ g := mul_le_of_le_one_left (by positivity) hc1le
  by_cases hcase : ∀ n, n < q → weightedCoeffSize v θ ρ g n ≤ c1 * gaussNorm v θ ρ g
  · obtain ⟨h, hh, ⟨x, hxA, hxe⟩, hhB, htop, hlow⟩ := exists_reduction_modulo_mul hS hqa hq hW hα hϑ1.le hE hcB hϑB hc1B
      (mul_pos hc1pos hBpos) hg hB
    have hh' : g - W * x = h := by rw [← hxe]; ring
    refine ⟨x, hxA, ?_, Or.inl ?_⟩
    · rw [← hxe]
      exact gaussNorm_le_of_forall_le fun n => (weightedCoeffSize_sub_le g h n).trans (max_le (hB n) (hhB n))
    · rw [hh']
      refine gaussNorm_le_of_forall_le fun n => ?_
      by_cases hn : q ≤ n
      · exact htop n hn
      · exact (weightedCoeffSize_le_max_sub g h n).trans (max_le (hcase n (by omega)) ((hlow n (by omega)).trans hϑB))
  · push Not at hcase
    obtain ⟨n1, hn1q, hn1⟩ := hcase
    obtain ⟨n0, hn0mem, hn0max⟩ := (Finset.range q).exists_max_image (weightedCoeffSize v θ ρ g)
      ⟨0, Finset.mem_range.mpr hq⟩
    have hn0q : n0 < q := Finset.mem_range.mp hn0mem
    have hδ : c1 * gaussNorm v θ ρ g < weightedCoeffSize v θ ρ g n0 :=
      lt_of_lt_of_le hn1 (hn0max n1 (Finset.mem_range.mpr hn1q))
    obtain ⟨h, hh, ⟨x, hxA, hxe⟩, hhB, htop, hlow⟩ := exists_reduction_modulo_mul hS hqa hq hW hα hϑ1.le hE
      (hcB.trans hδ.le) (hϑB.trans hδ.le) (hB n0) (lt_of_le_of_lt (by positivity) hδ) hg hB
    have hh' : g - W * x = h := by rw [← hxe]; ring
    refine ⟨x, hxA, ?_, Or.inr ?_⟩
    · rw [← hxe]
      exact gaussNorm_le_of_forall_le fun n => (weightedCoeffSize_sub_le g h n).trans (max_le (hB n) (hhB n))
    rw [hh']
    have hall : ∀ n, weightedCoeffSize v θ ρ h n ≤ weightedCoeffSize v θ ρ g n0 := fun n => by
      by_cases hn : q ≤ n
      · exact htop n hn
      · exact (weightedCoeffSize_le_max_sub g h n).trans (max_le (hn0max n (Finset.mem_range.mpr (by omega)))
          ((hlow n (by omega)).trans (hϑB.trans hδ.le)))
    have hexact : weightedCoeffSize v θ ρ h n0 = weightedCoeffSize v θ ρ g n0 := by
      have hl := hlow n0 hn0q
      have hlt : v (PowerSeries.coeff n0 (θ (g - h))) < v (PowerSeries.coeff n0 (θ g)) :=
        lt_of_mul_lt_mul_right (lt_of_le_of_lt hl (hϑB.trans_lt hδ)) (by positivity)
      have e : PowerSeries.coeff n0 (θ h) =
          PowerSeries.coeff n0 (θ g) - PowerSeries.coeff n0 (θ (g - h)) := by
        rw [map_sub, map_sub]; ring
      show v (PowerSeries.coeff n0 (θ h)) * ρ ^ n0 = v (PowerSeries.coeff n0 (θ g)) * ρ ^ n0
      rw [e, v.map_sub_eq_of_lt_left hlt]
    have hpos0 : 0 < weightedCoeffSize v θ ρ h n0 := by
      rw [hexact]; exact lt_of_le_of_lt (by positivity) hδ
    have hh0 : h ≠ 0 := by
      intro h0; rw [h0, weightedCoeffSize_zero_left] at hpos0; exact lt_irrefl _ hpos0
    obtain ⟨j, hj, -⟩ := exists_dominant_index_eq_gaussNorm hS hh hh0
    have hjn : j = n0 := by
      by_contra hne
      have := hj n0 (Ne.symm hne)
      have h2 := hall j
      rw [← hexact] at h2
      exact lt_irrefl _ (lt_of_lt_of_le this h2)
    subst hjn
    have hj0 : j = 0 := by
      by_contra hne
      exact hmin h hh j (Nat.pos_of_ne_zero hne) hn0q hj
    subst hj0
    exact isIndexZero_of_dominant_zero hS hh0 hj

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.WeierstrassDivision
