import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeierstrassGaussNormStep
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

namespace WeierstrassDivision

open Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c : ℝ≥0} {A : Subalgebra k K}

lemma exists_mul_gaussNorm_sub_le_max_pow_or_isIndexZero {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hS : IsConvergentStableFamily v θ ρ A c) {a q : ℕ}
    (hqa : q = p ^ a) (hq : 0 < q) {W α : K} (hW : W ∈ A) (hα : α ∈ A) {ϑ : ℝ≥0} (hϑ1 : ϑ < 1)
    (hE : ∀ n, Desingularization.NonarchimedeanAnalysis.WeightedGaussNorm.weightedCoeffNorm v ρ (θ (W * α) - PowerSeries.X ^ q) n ≤ ϑ * ρ ^ q)
    (hmin : ∀ g ∈ A, ∀ j, 0 < j → j < q → ¬ ∀ m, m ≠ j → weightedCoeffSize v θ ρ g m < weightedCoeffSize v θ ρ g j) :
    ∀ N : ℕ, ∀ g ∈ A, ∃ x ∈ A, gaussNorm v θ ρ (W * x) ≤ gaussNorm v θ ρ g ∧
      (gaussNorm v θ ρ (g - W * x) ≤ max (max c ϑ) (1 / 2) ^ N * gaussNorm v θ ρ g ∨ IsIndexZero v θ ρ (g - W * x)) := by
  intro N
  induction N with
  | zero =>
    intro g hg
    refine ⟨0, A.zero_mem, ?_, Or.inl ?_⟩ <;> simp [gaussNorm_zero]
  | succ N ih =>
    intro g hg
    obtain ⟨x, hxA, hx1, hx2⟩ := ih g hg
    rcases hx2 with hx2 | hx2
    · have hhA : g - W * x ∈ A := A.sub_mem hg (A.mul_mem hW hxA)
      have hgh : gaussNorm v θ ρ (g - W * x) ≤ gaussNorm v θ ρ g :=
        gaussNorm_le_of_forall_le fun n => (weightedCoeffSize_sub_le _ _ n).trans
          (max_le (weightedCoeffSize_le_gaussNorm hS hg n) ((weightedCoeffSize_le_gaussNorm hS (A.mul_mem hW hxA) n).trans hx1))
      obtain ⟨y, hyA, hy1, hy2⟩ := exists_mul_gaussNorm_sub_le_max_or_isIndexZero hS hqa hq hW hα hϑ1 hE hmin hhA
      have e : g - W * (x + y) = (g - W * x) - W * y := by ring
      refine ⟨x + y, A.add_mem hxA hyA, ?_, ?_⟩
      · rw [mul_add]
        refine gaussNorm_le_of_forall_le fun n => (weightedCoeffSize_add_le _ _ n).trans (max_le ?_ ?_)
        · exact (weightedCoeffSize_le_gaussNorm hS (A.mul_mem hW hxA) n).trans hx1
        · exact (weightedCoeffSize_le_gaussNorm hS (A.mul_mem hW hyA) n).trans (hy1.trans hgh)
      · rw [e]
        refine hy2.imp_left fun h => h.trans ?_
        calc max (max c ϑ) (1 / 2) * gaussNorm v θ ρ (g - W * x)
            ≤ max (max c ϑ) (1 / 2) * (max (max c ϑ) (1 / 2) ^ N * gaussNorm v θ ρ g) :=
              mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = max (max c ϑ) (1 / 2) ^ (N + 1) * gaussNorm v θ ρ g := by ring
    · exact ⟨x, hxA, hx1, Or.inr hx2⟩

end

end WeierstrassDivision

open Desingularization.SemistableReduction.AlgClosedValuedFields.WeierstrassDivision in
theorem existsWeierstrassDivisor {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsWeierstrassDivisor k := by
  intro K _ _ v θ ρ c A hS
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨q, a, W, hqa, hW, hWi, hmin⟩ := exists_prime_pow_dominant_index (p := p) hS
  have hq : 0 < q := by rw [hqa]; exact pow_pos (Fact.out : p.Prime).pos a
  obtain ⟨α, hα, ϑ, hϑ1, hE⟩ := exists_mul_near_X_pow hS hq hW hWi
  refine ⟨W, hW, ⟨q, hq, hWi⟩, fun g hg ε hε => ?_⟩
  have hc1 : max (max c ϑ) (1 / 2 : ℝ≥0) < 1 := max_lt (max_lt hS.lt hϑ1) (by norm_num)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max (max c ϑ) (1 / 2 : ℝ≥0) ^ N * gaussNorm v θ ρ g ≤ ε := by
    by_cases h0 : gaussNorm v θ ρ g = 0
    · exact ⟨0, by rw [h0, mul_zero]; exact hε.le⟩
    · obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.mpr h0)) hc1
      exact ⟨N, ((lt_div_iff₀ (pos_iff_ne_zero.mpr h0)).mp hN).le⟩
  obtain ⟨x, hx, h1, h2⟩ := exists_mul_gaussNorm_sub_le_max_pow_or_isIndexZero hS hqa hq hW hα hϑ1 hE hmin N g hg
  exact ⟨x, hx, h1, h2.imp_left fun h => h.trans hN⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields
