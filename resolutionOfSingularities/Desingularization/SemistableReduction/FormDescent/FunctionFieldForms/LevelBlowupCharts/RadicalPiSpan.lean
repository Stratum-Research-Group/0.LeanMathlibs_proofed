import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupRadical
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.FormModelNormalizedBlowup
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalChartForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FormModelPoints
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationRingExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationSpecLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LocallyGeneratedIdeal
import Mathlib
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.BaseChangeBlowupChart
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.NormalizedBlowupFormCover
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts
open Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

theorem piSpanIsRadical_of_isCoveredByFormCharts (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍)
    (hSL : IsCoveredByFormCharts L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J)) : PiSpanIsRadical s 𝔍 := by
  intro S' hS' y m hy hym hm
  have hB := specLocalization_discreteSubfield L
  have hV := varietyProperties_discreteSubfield L
  have h𝒴 := ((normalizedBlowupCharts_of_normalizationIsFG hRF L).var s.var h𝔍).1
  obtain ⟨B0, hB0, hSB, hBY⟩ := hV.pt h𝒴 hS'
  have hSn : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal S' := (hB.pt ⟨B0, hB0, hSB⟩).2.1
  have hπS : L.uniformizerForm ∈ S' := uniformizerForm_mem L S'
  suffices hz : y / L.uniformizerForm ∈ S' from
    mem_span_singleton_iff_of_valuation.2 ⟨_, hz, by rw [div_mul_cancel₀ _ (LevelIdeal.uniformizerForm_ne_zero L)]⟩
  refine hSn _ (hB.normal_val.2 fun O hO hSO => ?_)
  by_cases hv : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn O
  swap
  · have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn O L.uniformizerForm := by
      by_contra h
      exact hv ⟨hSO hπS, h⟩
    rw [div_eq_mul_inv]
    exact mul_mem (hSO hy) hU.2.2
  obtain ⟨hOl, -, -⟩ := hB.val hO
  obtain ⟨S1, ⟨hS1B, hOS1⟩, -⟩ := hB.centre hOl ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hSB).trans hSO)
  have hS1Y : S1 ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍 := hBY hS1B
  have hSS1 : S' ≤ S1 := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_isLocalizationOf_of_dominates (hB.spec_iff.1 hSB).2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hS1B) hSO hOS1
  obtain ⟨S0, hS0, j, hj, hj0, B1, hB1, hspec, hdom⟩ := id hS1Y
  have hOS0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O S0 := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.dominates_trans hdom hOS1
  have hvS0 : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S0 := ⟨uniformizerForm_mem L S0, fun hU => hv.2 (LevelIdeal.isUnitIn_mono hOS0.1 hU)⟩
  have hPts := formModelPoints kk g K X L s hX
  obtain ⟨R0, hR0, hR0V, rfl⟩ := hPts.2 S0 hS0 hvS0
  obtain ⟨W, hW, hdn, -, hWd⟩ := valuationRingExtendsFromForm kk g K L O hO hv
  have hWR0 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R0 := by
    have := hWd _ hOS0
    rwa [← hPts.1 R0 hR0 hR0V] at this
  obtain ⟨R1, hR1, hWR1⟩ := exists_mem_normalizedBlowup_dominates hX hJ hR0 hW hWR0
  obtain ⟨S2, hS2, hR1S2⟩ := exists_mem_normalizedBlowup_model_dominated hX h𝔍 hD hR1
  have hOR1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates O (L.restrictSubalgebra R1) := by rw [← hdn]; exact dominates_restrictSubalgebra L hWR1
  have e12 : S1 = S2 := hV.dom_eq h𝒴 hS1Y hS2 hOl hOS1 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.dominates_trans hR1S2 hOR1)
  have hle : S' ≤ L.restrictSubalgebra R1 := hSS1.trans (by rw [e12]; exact hR1S2.1)
  obtain ⟨𝒜, -, h𝒜, hcov⟩ := hSL
  rw [hcov] at hR1
  obtain ⟨A, hA, hR1A⟩ := Set.mem_iUnion₂.1 hR1
  have h3 := mem_span_uniformizerForm_of_pow_mem L (h𝒜 A hA).1 (h𝒜 A hA).2 hR1A (hle hy) hm (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.span_mono hle hym)
  obtain ⟨z, hz, e⟩ := mem_span_singleton_iff_of_valuation.1 h3
  rw [e, mul_div_cancel_right₀ _ (LevelIdeal.uniformizerForm_ne_zero L)]
  exact hOR1.1 hz

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem existsFormModelBlowupOfIsCoveredByFormCharts : ExistsFormModelBlowupOfIsCoveredByFormCharts.{u} := by
  intro kk _ _ g hRF K _ _ L X s J 𝔍 hX hJ h𝔍 hD hSL
  exact ⟨NormalizedBlowupCharts.formModelNormalizedBlowup hRF hX h𝔍 hD (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.piSpanIsRadical_of_isCoveredByFormCharts hRF hX hJ h𝔍 hD hSL), rfl⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
