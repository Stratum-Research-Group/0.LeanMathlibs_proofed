import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.ChartFiniteGeneration
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.UniformizerSections
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizationPointsRestriction
import Mathlib
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizedModels
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizedClosureVariety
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
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem chartFGAndHasFractionField : ChartFGAndHasFractionField.{u} := by
  intro p _ k _ _ _ O _ _ _ g ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn i U hU
  have := Desingularization.SemistableReduction.SemistableCharts.ChartSections.isClosedImmersion_of_isIso_sigmaDesc G γ i
  exact ⟨Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.chart_fg_of_locallyOfFiniteType g ι f (Mg i) (γ i) (fun c => (hg.2.2.1 c).1) (hs i) U.2 hU,
    Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.hasFractionField_chart g ι f (Mg i) (γ i) (hs i) (hn i) U.2 hU⟩

theorem normalizedClosureIsVariety : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedClosureIsVariety.{u} := normalizedClosureIsVariety_of_chartFGAndHasFractionField chartFGAndHasFractionField

theorem nonverticalPointsEqStalks : NonverticalPointsEqStalks.{u} := by
  intro p _ k _ _ _ O _ _ _ g ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn i R hRX hv
  have := Desingularization.SemistableReduction.SemistableCharts.ChartSections.isClosedImmersion_of_isIso_sigmaDesc G γ i
  obtain ⟨U, hU, hRU⟩ := hRX
  exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.exists_eq_stalkSubalgebra_of_not_isVertical g ι f (Mg i) (γ i) (hs i) (hn i) U.2 hU hRU hv

theorem existsNormalizedModels_of_subfieldForms_of_existsCharts (hex : FieldFormExistsOverSubfield.{u}) (hdir : FieldFormsDirectedOverSubfield.{u}) (hess : EssFiniteTypeOfFG.{u}) (h1B : AdjoinHasFormOverSubfield.{u}) (h0B : HasFormMonotoneOverSubfield.{u}) (hnl : FormOfNormalizationEqIntegralClosureOverSubfield.{u})
    (h4B : FormOfLocalizationEqOverSubfield.{u}) (hlo : ExistsPrimeLyingOverOverSubfield.{u}) (h5 : ExistsChartsForComponentModels.{u}) : ExistsNormalizedModelsOfGenericComponents.{u} :=
  existsNormalizedModels_of_chartFG_of_normalizedClosure hdir chartFGAndHasFractionField _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.normalizedClosureIsVariety nonverticalPointsEqStalks (normalizationPointsRestrictEventually_of_subfieldForms hex hdir hess h1B h0B hnl h4B hlo) h5

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
