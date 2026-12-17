import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizationSpecDescent
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizationChart
import Mathlib
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizedModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableComponents
import Desingularization.SemistableReduction.FormDescent.Toroidalization.NormalizedComponentModels
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionOfFiniteNormalization
import Desingularization.SemistableReduction.FormDescent.Toroidalization.GenericFiberDisjointUnion
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem normalizationPointsRestrictEventually_of_subfieldForms (hex : FieldFormExistsOverSubfield.{u}) (hdir : FieldFormsDirectedOverSubfield.{u}) (hess : EssFiniteTypeOfFG.{u}) (hAdjoinHasForm : AdjoinHasFormOverSubfield.{u}) (hHasFormMonotone : HasFormMonotoneOverSubfield.{u}) (hnl : FormOfNormalizationEqIntegralClosureOverSubfield.{u})
    (hFormOfLocalizationEq : FormOfLocalizationEqOverSubfield.{u}) (hlo : ExistsPrimeLyingOverOverSubfield.{u}) : NormalizationPointsRestrictEventually.{u} := by
  intro p _ kk _ _ _ g hR K _ _ A hA hF
  obtain ⟨L₀⟩ : Nonempty (FunctionFieldFormOverFracField g K) := hex kk g g.F₀ K (isDiscreteAlgebraicBase_baseSubfield g) (hess kk g K A hA hF)
  obtain ⟨L₁, h⟩ := EventuallyLarge.and (hdir kk g g.F₀ K (isDiscreteAlgebraicBase_baseSubfield g)).1 (Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.eventuallyLarge_isChartDefinedOverForm_of_fg hdir hAdjoinHasForm hHasFormMonotone L₀ A hA)
    (Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.eventuallyLarge_isChartDefinedOverForm_of_fg hdir hAdjoinHasForm hHasFormMonotone L₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) (hR K A hA hF))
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
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt _ Q, ⟨Q, hQ, rfl⟩, by rw [hFormOfLocalizationEq kk g g.F₀ K L _ Q hQ hcB, hQP]⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
