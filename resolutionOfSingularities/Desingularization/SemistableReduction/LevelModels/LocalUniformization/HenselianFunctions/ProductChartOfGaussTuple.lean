import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialChartOfGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace MonomialChartOfGaussTuple
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isAffineModel_sup_of_le_centerSubalgebra {L : IntermediateField k Ω} {B S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hB : IsAffineModel w L B) (hS : S.FG)
    (hSle : S ≤ localizationAtCenterSubalgebra w B) : IsAffineModel w L (B ⊔ S) ∧ localizationAtCenterSubalgebra w (B ⊔ S) = localizationAtCenterSubalgebra w B := by
  have hle : B ⊔ S ≤ localizationAtCenterSubalgebra w B := sup_le (le_centerSubalgebra B) hSle
  refine ⟨⟨hB.1.sup hS, fun f hf => valuation_le_one_of_mem_centerSubalgebra hB.2.1 f (hle hf), fun f => ⟨fun hf => ?_, ?_⟩⟩,
    le_antisymm (centerSubalgebra_le_centerSubalgebra hle) (centerSubalgebra_mono le_sup_left)⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
    exact ⟨g, le_sup_left (α := Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) hg, h,
      le_sup_left (α := Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω) hh, rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact L.div_mem (centerSubalgebra_le_restrictScalars hB.le_restrictScalars (hle hg)) (centerSubalgebra_le_restrictScalars hB.le_restrictScalars (hle hh))

end MonomialChartOfGaussTuple

namespace BallDynamics

theorem existsProductChartOfGaussTuple {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    [IsAlgClosed Ω] [CompleteSpace Ω] (hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : ExistsProductChartOfGaussTuple k Ω := by
  intro K C A hA hCR m z r hr hG
  have hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExistsProductChart k Ω (normValuation Ω) := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.existsProductChart_of_isGround hw
  have hCA := MonomialChartOfGaussTuple.hasMonomialDenominatorsOver_of_eq_localizationAtCenter C A hCR
  obtain ⟨C', hle, hden, hx, hz⟩ := MonomialChartOfGaussTuple.exists_monomialChart_of_isGaussTuple hP K C A hCA m z r hr hG
  obtain ⟨B, hB, hBR⟩ := C'.exists_isAffineModel_eq_centerSubalgebra
  have hS : (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z)).FG :=
    hA.1.sup ⟨(Set.finite_range z).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hSle : A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z) ≤ localizationAtCenterSubalgebra (normValuation Ω) B := hBR ▸ hden.1
  obtain ⟨hA', hctr⟩ := MonomialChartOfGaussTuple.isAffineModel_sup_of_le_centerSubalgebra hB hS hSle
  refine ⟨C', B ⊔ (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z)), hA', ?_, le_sup_right,
    hden, hle, hx, hz, ?_⟩
  · rw [← coe_centerSubalgebra, hctr, hBR]
  · intro f hf
    obtain ⟨b, hb, hbm, hfb⟩ := hden.2 f hf
    have hAC : A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z) ≤
        C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range z) :=
      sup_le_sup_right hCA.1 _
    exact ⟨f * b, hAC hfb, b, hAC hb, hbm, by rw [mul_div_cancel_right₀ _ hbm.ne_zero]⟩

end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
