import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ChartFiniteGeneration
import Desingularization.SemistableReduction.GroundFieldChange.ModelCharts.NormalCondition
import Desingularization.SemistableReduction.GroundFieldChange.ModelCharts.VariableCondition

open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

theorem chartCondition : ModelChartIsFGWithFractionField.{u} := by
  intro k _ _ _ O _ _ _ g _ ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn i U hU
  have := Desingularization.SemistableReduction.SemistableCharts.ChartSections.isClosedImmersion_of_isIso_sigmaDesc G γ i
  exact ⟨Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.chart_fg_of_locallyOfFiniteType g ι f (Mg i) (γ i) (fun c => (hg.2.2.1 c).1) (hs i) U.2 hU,
    Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.hasFractionField_chart g ι f (Mg i) (γ i) (hs i) (hn i) U.2 hU⟩

theorem variableCondition : IntegralModelIsVariety.{u} := variableCondition_of_chartCondition chartCondition

theorem componentCondition : HorizontalModelPointsComeFromGenericFiber.{u} := by
  intro k _ _ _ O _ _ _ g _ ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn i R hRX hv
  have := Desingularization.SemistableReduction.SemistableCharts.ChartSections.isClosedImmersion_of_isIso_sigmaDesc G γ i
  obtain ⟨U, hU, hRU⟩ := hRX
  exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.exists_eq_stalkSubalgebra_of_not_isVertical g ι f (Mg i) (γ i) (hs i) (hn i) U.2 hU hRU hv

theorem fiberCondition_of_localHypotheses_of_compatibility (hex : FieldFormExistsOverSubfield.{u}) (hdir : FieldFormsDirectedOverSubfield.{u}) (hess : EssFiniteTypeOfFG.{u}) (h1B : AdjoinHasFormOverSubfield.{u}) (h0B : HasFormMonotoneOverSubfield.{u}) (hnl : FormOfNormalizationEqIntegralClosureOverSubfield.{u})
    (h4B : FormOfLocalizationEqOverSubfield.{u}) (hlo : ExistsPrimeLyingOverOverSubfield.{u}) (h5 : ExistsFiniteChartsCompatibleWithBaseChange.{u}) : ExistsDictionaryOfNormalComponents.{u} :=
  fiberCondition_of_chart_of_compatibility hdir chartCondition variableCondition componentCondition (normalCondition_of_localHypotheses hex hdir hess h1B h0B hnl h4B hlo) h5

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
