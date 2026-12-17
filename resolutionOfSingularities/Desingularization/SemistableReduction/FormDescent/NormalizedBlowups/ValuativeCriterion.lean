import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizedBlowupLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelSemistable
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.FormModelBlowup
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.ConcaveFunctionIdeal
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LevelSemistability
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.TrivialGradingFrame
import Desingularization.SemistableReduction.FormDescent.Toroidalization.GoodModelOfRelativeResolution
import Desingularization.SemistableReduction.FormDescent.Toroidalization.FormDescentHypothesis
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem existsGoodModelOfRelativeResolution_of_formDescent (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) : ExistsGoodModelOfRelativeResolution.{u} := by
  intro p _ kk _ _ _ g rft K _ _ _ F c hc hπ _ hE
  have hO := algebraFamilyMonoidHypotheses_of_isAlgClosed g rft (h p kk g rft)
  exact exists_normalizedBlowup_hasLogCoordinates g (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.valuativeTest g.vE hO) F c hc hπ hE
    fun I hI => ((StandingAxioms.normalizedBlowupProperties g hO).var F.var hI).1

theorem existsGoodNormalizedBlowup_of_formDescent (h : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.FormDescentProperties.{u}) : ExistsGoodNormalizedBlowupOfRelativeExtension.{u} := by
  intro p _ kk _ _ _ g rft t51 K _ _ X hF hV hh
  obtain ⟨F, rfl, hπ, hpp⟩ := existsTrivialGradingFrameOfVariety p kk g K X hF hV hh
  let c : PresentationChain F F.X := Desingularization.SemistableReduction.LevelSubrings.LaurentSeriesValuedField.trivialPresentationChain F ((h p kk g rft).levEx (FieldOfDefinition.essFiniteType_of_isFunctionField g hF))
  exact existsGoodModelOfRelativeResolution_of_formDescent h p kk g rft K hF F c rfl hπ hpp (t51 _ ⟨K, 0, F, c, hpp⟩ le_rfl)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
