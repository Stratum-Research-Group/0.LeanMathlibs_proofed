import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Mathlib.FieldTheory.SeparableClosure
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_sub_le_max (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_eq_of_norm_sub_lt {x c : Ω} (h : ‖x - c‖ < ‖x‖) : ‖c‖ = ‖x‖ := by
  have h1 : ‖c‖ ≤ max ‖x‖ ‖x - c‖ := by
    have := norm_sub_le_max x (x - c)
    rwa [sub_sub_cancel] at this
  have h2 : ‖x‖ ≤ max ‖c‖ ‖x - c‖ := by
    have := IsUltrametricDist.norm_add_le_max c (x - c)
    rwa [add_sub_cancel] at this
  rcases le_total ‖c‖ ‖x - c‖ with h3 | h3
  · rw [max_eq_right h3] at h2
    linarith
  · rw [max_eq_left h3] at h2
    rw [max_eq_left h.le] at h1
    linarith

def IsLimitOfElements (F : IntermediateField k Ω) (x : Ω) : Prop := ∀ ε : ℝ, 0 < ε → ∃ c ∈ F, ‖x - c‖ < ε

theorem coe_normValuation_apply (x : Ω) : ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem mem_henselization_iff {F : IntermediateField k Ω} {x : Ω} :
    x ∈ henselization (normValuation Ω) F ↔ IsSeparable F x ∧ IsLimitOfElements F x := by
  refine and_congr_right fun _ => ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩
  · obtain ⟨c, hc, hlt⟩ := h ⟨ε, hε.le⟩ hε
    exact ⟨c, hc, (coe_normValuation_apply (x - c)).symm.trans_lt (NNReal.coe_lt_coe.2 hlt)⟩
  · obtain ⟨c, hc, hlt⟩ := h (ε : ℝ) (by exact_mod_cast hε)
    refine ⟨c, hc, ?_⟩
    rw [← NNReal.coe_lt_coe, coe_normValuation_apply]
    exact hlt

theorem isLimitOfElements_of_mem {F : IntermediateField k Ω} {x : Ω} (hx : x ∈ F) : IsLimitOfElements F x :=
  fun ε hε => ⟨x, hx, by simpa using hε⟩

theorem isLimitOfElements_add {F : IntermediateField k Ω} {x y : Ω} (hx : IsLimitOfElements F x) (hy : IsLimitOfElements F y) : IsLimitOfElements F (x + y) := by
  intro ε hε
  obtain ⟨c, hc, h1⟩ := hx ε hε
  obtain ⟨d, hd, h2⟩ := hy ε hε
  refine ⟨c + d, add_mem hc hd, ?_⟩
  have : x + y - (c + d) = (x - c) + (y - d) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem isLimitOfElements_mul {F : IntermediateField k Ω} {x y : Ω} (hx : IsLimitOfElements F x) (hy : IsLimitOfElements F y) : IsLimitOfElements F (x * y) := by
  intro ε hε
  set M := max ‖x‖ ‖y‖ + 1
  have hM : 0 < M := by positivity
  have hxM : ‖x‖ < M := by
    have := le_max_left ‖x‖ ‖y‖
    linarith
  have hyM : ‖y‖ < M := by
    have := le_max_right ‖x‖ ‖y‖
    linarith
  obtain ⟨c, hc, h1⟩ := hx (ε / M) (by positivity)
  obtain ⟨d, hd, h2⟩ := hy (min 1 (ε / M)) (by positivity)
  refine ⟨c * d, mul_mem hc hd, ?_⟩
  have hdM : ‖d‖ ≤ M := by
    have : d = y - (y - d) := by ring
    rw [this]
    refine (norm_sub_le_max _ _).trans (max_le hyM.le ?_)
    exact (h2.trans_le (min_le_left _ _)).le.trans
      (by
        have := le_max_left ‖x‖ ‖y‖
        have := norm_nonneg x
        linarith)
  have e : x * y - c * d = x * (y - d) + (x - c) * d := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖x‖ * ‖y - d‖ ≤ M * ‖y - d‖ := by gcongr
      _ < M * (ε / M) := by gcongr; exact h2.trans_le (min_le_right _ _)
      _ = ε := by field_simp
  · rw [norm_mul]
    calc ‖x - c‖ * ‖d‖ ≤ ‖x - c‖ * M := by gcongr
      _ < (ε / M) * M := by gcongr
      _ = ε := by field_simp

theorem isLimitOfElements_inv {F : IntermediateField k Ω} {x : Ω} (hx : IsLimitOfElements F x) : IsLimitOfElements F x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simpa using hx
  intro ε hε
  have hn : 0 < ‖x‖ := norm_pos_iff.2 h0
  obtain ⟨c, hc, h1⟩ := hx (min ‖x‖ (ε * ‖x‖ ^ 2)) (by positivity)
  have hcx : ‖c‖ = ‖x‖ := norm_eq_of_norm_sub_lt (h1.trans_le (min_le_left _ _))
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hcx
    linarith
  refine ⟨c⁻¹, inv_mem hc, ?_⟩
  have e : x⁻¹ - c⁻¹ = (c - x) / (x * c) := by field_simp
  rw [e, norm_div, norm_mul, hcx, ← norm_neg, neg_sub, div_lt_iff₀ (by positivity)]
  have := h1.trans_le (min_le_right _ _)
  nlinarith

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.HenselizationField
