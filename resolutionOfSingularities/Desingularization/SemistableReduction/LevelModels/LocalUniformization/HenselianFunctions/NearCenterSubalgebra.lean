import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.NearCenterSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem le_one_of_mem_localizationAtCenter {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hB : ∀ f ∈ B, w f ≤ 1) {f : Ω} (hf : f ∈ localizationAtCenter w B) :
    w f ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  rw [map_div₀, h1, div_one]
  exact hB g hg

theorem mul_sub_mul_lt_one {y z y₀ z₀ : Ω} (hy : w y ≤ 1) (hz₀ : w z₀ ≤ 1) (h1 : w (y - y₀) < 1)
    (h2 : w (z - z₀) < 1) : w (y * z - y₀ * z₀) < 1 := by
  have e : y * z - y₀ * z₀ = y * (z - z₀) + (y - y₀) * z₀ := by ring
  rw [e]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hy) h2
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hz₀) h1

def nearCenterSubalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) (hB : ∀ f ∈ B, w f ≤ 1) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω where
  carrier := {y | w y ≤ 1 ∧ ∃ y₀ ∈ localizationAtCenter w B, w (y - y₀) < 1}
  mul_mem' := by
    rintro y z ⟨hy, y₀, hy₀, hyy⟩ ⟨hz, z₀, hz₀, hzz⟩
    refine ⟨by rw [map_mul]; exact mul_le_one' hy hz, y₀ * z₀, (localizationAtCenterSubalgebra w B).mul_mem hy₀ hz₀, ?_⟩
    exact mul_sub_mul_lt_one hy (le_one_of_mem_localizationAtCenter hB hz₀) hyy hzz
  add_mem' := by
    rintro y z ⟨hy, y₀, hy₀, hyy⟩ ⟨hz, z₀, hz₀, hzz⟩
    refine ⟨le_trans (w.map_add _ _) (max_le hy hz), y₀ + z₀, (localizationAtCenterSubalgebra w B).add_mem hy₀ hz₀, ?_⟩
    have e : y + z - (y₀ + z₀) = (y - y₀) + (z - z₀) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt hyy hzz)
  algebraMap_mem' c := ⟨hB _ (B.algebraMap_mem c), algebraMap k Ω c, (localizationAtCenterSubalgebra w B).algebraMap_mem c, by
    change w (algebraMap k Ω c - algebraMap k Ω c) < 1
    simp⟩

theorem exists_mem_localizationAtCenter_sub_lt_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hB : ∀ f ∈ B, w f ≤ 1) {f : Ω} (hf : f ∈ localHenselization w B) :
    ∃ f₁ ∈ localizationAtCenter w B, w (f - f₁) < 1 := by
  obtain ⟨G, θ₀, θ, -, -, hθ₀, -, -, hθθ, g, hg, h, hh, h1, rfl⟩ := hf
  have hθ₀1 := le_one_of_mem_localizationAtCenter hB hθ₀
  have hθ1 : w θ ≤ 1 := by
    have e : θ = (θ - θ₀) + θ₀ := by ring
    rw [e]
    exact le_trans (w.map_add _ _) (max_le hθθ.le hθ₀1)
  have hle : B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ} ≤ nearCenterSubalgebra B hB := by
    refine sup_le (fun y hy => ⟨hB y hy, y, ⟨y, hy, 1, B.one_mem, by simp, by simp⟩, by simp⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ rfl
    exact ⟨hθ1, θ₀, hθ₀, hθθ⟩
  obtain ⟨hg1, g₀, hg₀, hgg⟩ := hle hg
  obtain ⟨-, h₀, hh₀, hhh⟩ := hle hh
  have hh₀1 : w h₀ = 1 := by
    rw [← h1]
    exact Valuation.map_eq_of_sub_lt w (by rw [h1, ← Valuation.map_neg, neg_sub]; exact hhh)
  have hmem : g₀ / h₀ ∈ localizationAtCenter w B := by
    have : g₀ / h₀ ∈ localizationAtCenter w (localizationAtCenterSubalgebra w B) := ⟨g₀, hg₀, h₀, hh₀, hh₀1, rfl⟩
    have e := congrArg (fun S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω => (S : Set Ω)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_centerSubalgebra (w := w) B)
    exact (show (localizationAtCenter w (localizationAtCenterSubalgebra w B)) = localizationAtCenter w B from e) ▸ this
  refine ⟨g₀ / h₀, hmem, ?_⟩
  have h0 : h ≠ 0 := by
    rintro rfl
    simp at h1
  have h00 : h₀ ≠ 0 := by
    rintro rfl
    simp at hh₀1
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

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.NearCenterSubalgebra
