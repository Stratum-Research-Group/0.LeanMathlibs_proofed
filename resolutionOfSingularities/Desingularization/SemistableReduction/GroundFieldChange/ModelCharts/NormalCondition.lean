import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizationSpecDescent
import Desingularization.SemistableReduction.GroundFieldChange.ModelCharts.ModelChartsAndBaseChange

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

theorem normalCondition_of_localHypotheses (hex : FieldFormExistsOverSubfield.{u}) (hdir : FieldFormsDirectedOverSubfield.{u}) (hess : EssFiniteTypeOfFG.{u}) (h1B : AdjoinHasFormOverSubfield.{u}) (h0B : HasFormMonotoneOverSubfield.{u}) (hnl : FormOfNormalizationEqIntegralClosureOverSubfield.{u})
    (h4B : FormOfLocalizationEqOverSubfield.{u}) (hlo : ExistsPrimeLyingOverOverSubfield.{u}) : EventuallyNormalizationCommutesWithBaseChange.{u} := by
  intro kk _ _ _ g _ hR K _ _ A hA hF
  obtain ⟨L₀⟩ : Nonempty (FunctionFieldFormOverFracField g K) := hex kk g g.F₀ K (isDiscreteAlgebraicBase_baseSubfield g) (hess kk g K A hA hF)
  obtain ⟨L₁, h⟩ := EventuallyLarge.and (hdir kk g g.F₀ K (isDiscreteAlgebraicBase_baseSubfield g)).1 (Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.eventuallyLarge_isChartDefinedOverForm_of_fg hdir h1B h0B L₀ A hA)
    (Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.eventuallyLarge_isChartDefinedOverForm_of_fg hdir h1B h0B L₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) (hR K A hA hF))
  refine ⟨L₁, fun L hL T hT => ?_⟩
  obtain ⟨hcA, hcB⟩ := h L hL
  obtain ⟨R₀, hR₀, hT1, -⟩ := hT
  have hT2 : T ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (L.restrictSubalgebra A)) := Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.mem_spec_normalization_of_mem_spec_normalization_point hR₀ hT1
  have heq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (L.restrictSubalgebra A) = L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := by
    ext y
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff, hnl kk g g.F₀ K L A hcA hcB y]
  rw [heq] at hT2
  obtain ⟨P, hP, rfl⟩ := hT2
  obtain ⟨Q, hQ, hQP⟩ := hlo kk g g.F₀ K L _ hcB P hP
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt _ Q, ⟨Q, hQ, rfl⟩, by rw [h4B kk g g.F₀ K L _ Q hQ hcB, hQP]⟩

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
