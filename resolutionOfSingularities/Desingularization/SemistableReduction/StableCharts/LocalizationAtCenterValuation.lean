import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.ChartDescentAndHenselRoots
import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.LocalizationAtCenterValuation
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_le_one_of_mem_localizationAtCenter {B : Subalgebra k Ω} (hB : ∀ f ∈ B, w f ≤ 1) {f : Ω} (hf : f ∈ localizationSetAtCenter w B) :
    w f ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  rw [map_div₀, h1, div_one]
  exact hB g hg

theorem valuation_mul_sub_mul_lt_one {y z y₀ z₀ : Ω} (hy : w y ≤ 1) (hz₀ : w z₀ ≤ 1) (h1 : w (y - y₀) < 1)
    (h2 : w (z - z₀) < 1) : w (y * z - y₀ * z₀) < 1 := by
  have e : y * z - y₀ * z₀ = y * (z - z₀) + (y - y₀) * z₀ := by ring
  rw [e]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hy) h2
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hz₀) h1

def congrLocalizationAtCenterSubalgebra (B : Subalgebra k Ω) (hB : ∀ f ∈ B, w f ≤ 1) : Subalgebra k Ω where
  carrier := {y | w y ≤ 1 ∧ ∃ y₀ ∈ localizationSetAtCenter w B, w (y - y₀) < 1}
  mul_mem' := by
    rintro y z ⟨hy, y₀, hy₀, hyy⟩ ⟨hz, z₀, hz₀, hzz⟩
    refine ⟨by rw [map_mul]; exact mul_le_one' hy hz, y₀ * z₀, (localizationAtCenterSubalgebra w B).mul_mem hy₀ hz₀, ?_⟩
    exact valuation_mul_sub_mul_lt_one hy (valuation_le_one_of_mem_localizationAtCenter hB hz₀) hyy hzz
  add_mem' := by
    rintro y z ⟨hy, y₀, hy₀, hyy⟩ ⟨hz, z₀, hz₀, hzz⟩
    refine ⟨le_trans (w.map_add _ _) (max_le hy hz), y₀ + z₀, (localizationAtCenterSubalgebra w B).add_mem hy₀ hz₀, ?_⟩
    have e : y + z - (y₀ + z₀) = (y - y₀) + (z - z₀) := by ring
    rw [e]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt hyy hzz)
  algebraMap_mem' c := ⟨hB _ (B.algebraMap_mem c), algebraMap k Ω c, (localizationAtCenterSubalgebra w B).algebraMap_mem c, by simp⟩

theorem exists_mem_localizationAtCenter_valuation_sub_lt_one {B : Subalgebra k Ω} (hB : ∀ f ∈ B, w f ≤ 1) {f : Ω} (hf : f ∈ localHenselization w B) :
    ∃ f₁ ∈ localizationSetAtCenter w B, w (f - f₁) < 1 := by
  obtain ⟨G, θ₀, θ, -, -, hθ₀, -, -, hθθ, g, hg, h, hh, h1, rfl⟩ := hf
  have hθ₀1 := valuation_le_one_of_mem_localizationAtCenter hB hθ₀
  have hθ1 : w θ ≤ 1 := by
    have e : θ = (θ - θ₀) + θ₀ := by ring
    rw [e]
    exact le_trans (w.map_add _ _) (max_le hθθ.le hθ₀1)
  have hle : B ⊔ Algebra.adjoin k {θ} ≤ congrLocalizationAtCenterSubalgebra B hB := by
    refine sup_le (fun y hy => ⟨hB y hy, y, ⟨y, hy, 1, B.one_mem, by simp, by simp⟩, by simp⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ rfl
    exact ⟨hθ1, θ₀, hθ₀, hθθ⟩
  obtain ⟨hg1, g₀, hg₀, hgg⟩ := hle hg
  obtain ⟨-, h₀, hh₀, hhh⟩ := hle hh
  have hh₀1 : w h₀ = 1 := by
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt w (by rw [h1, ← Valuation.map_neg, neg_sub]; exact hhh)
  have hmem : g₀ / h₀ ∈ localizationSetAtCenter w B := by
    have : g₀ / h₀ ∈ localizationSetAtCenter w (localizationAtCenterSubalgebra w B) := ⟨g₀, hg₀, h₀, hh₀, hh₀1, rfl⟩
    have e := congrArg (fun S : Subalgebra k Ω => (S : Set Ω)) (Desingularization.SemistableReduction.LocalMonomialization.localizationAtCenterSubalgebra_idem (w := w) B)
    exact (show (localizationSetAtCenter w (localizationAtCenterSubalgebra w B)) = localizationSetAtCenter w B from e) ▸ this
  refine ⟨g₀ / h₀, hmem, ?_⟩
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  have h00 : h₀ ≠ 0 := by rintro rfl; simp at hh₀1
  have e : g / h - g₀ / h₀ = (g * h₀ - g₀ * h) / (h * h₀) := by field_simp
  rw [e, map_div₀, map_mul, h1, hh₀1, mul_one, div_one]
  have e2 : g * h₀ - g₀ * h = g * (h₀ - h) + (g - g₀) * h := by ring
  rw [e2]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hg1) ?_
    rw [← Valuation.map_neg, neg_sub]
    exact hhh
  · rw [map_mul, h1, mul_one]
    exact hgg

end Desingularization.SemistableReduction.FormalFlows.LocalizationAtCenterValuation
