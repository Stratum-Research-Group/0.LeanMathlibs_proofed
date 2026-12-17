import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedCoeffsOfMonomial
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.IntegralAlmostInvariant
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.OneUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace OneUnitNormBounds
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_le_one_of_norm_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_add_le_max (x - 1) 1
  rw [sub_add_cancel, norm_one] at h
  exact h.trans (max_le hx.le le_rfl)

theorem norm_eq_one_of_norm_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_eq_of_norm_sub_lt_norm (x := (1 : Ω)) (y := x) (by rw [norm_one]; exact hx)
  rw [h, norm_one]

theorem ne_zero_of_norm_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : x ≠ 0 := by
  intro h
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_eq_one_of_norm_sub_one_lt_one hx
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem norm_mul_sub_one_lt_one {x y : Ω} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) : ‖x * y - 1‖ < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
  rw [norm_mul]
  calc ‖x‖ * ‖y - 1‖ ≤ 1 * ‖y - 1‖ :=
        mul_le_mul_of_nonneg_right (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_le_one_of_norm_sub_one_lt_one hx) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hy

theorem norm_inv_sub_one_lt_one {x : Ω} (hx : ‖x - 1‖ < 1) : ‖x⁻¹ - 1‖ < 1 := by
  have h0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.ne_zero_of_norm_sub_one_lt_one hx
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.norm_eq_one_of_norm_sub_one_lt_one hx, inv_one, mul_one]
  exact hx

theorem norm_div_sub_one_lt_one {y x : Ω} (hx : x ≠ 0) (h : ‖y - x‖ < ‖x‖) : ‖y / x - 1‖ < 1 := by
  rw [div_sub_one hx, norm_div]
  exact (div_lt_one (norm_pos_iff.2 hx)).2 h

theorem norm_apply_sub_lt_of_isMonomial {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω}
    (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C.R C.x π) (f : C.R) (hf : C.IsMonomial (f : Ω)) : ‖π f - f‖ < ‖(f : Ω)‖ :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.ToricBallMoves.norm_sub_lt_of_isMonomial C hπ f hf

end OneUnitNormBounds
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
