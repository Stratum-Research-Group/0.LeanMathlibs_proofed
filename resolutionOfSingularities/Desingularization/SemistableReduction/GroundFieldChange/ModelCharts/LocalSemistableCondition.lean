import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.FormDescent
import Desingularization.SemistableReduction.GroundFieldChange.ModelCharts.ReductionLevel
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.LevelExtension

open scoped NNReal Pointwise
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

theorem unitIdeal_of_localCondition (h : LevelExtensionExists.{u}) : ExistsIdealNormalizedBlowupEqNormalizedBlowupComp.{u} := by
  intro kk _ _ _ g _ rft K _ _ X I 𝔨 L _ hV hI hIc hVv h𝔨 h𝔨c _ hXl hIl hVl h𝔨l
  have hE : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraFamilyMonoidHypotheses g.vE := algebraFamilyMonoidHypotheses_of_isAlgClosed g rft (h kk g rft)
  exact FiniteChartCover.exists_idealHasFormOnCharts_normalizedBlowup_eq (StandingAxioms.idealSheafProperties g hE) (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.extendByClosureProperties g.vE hE)
    (Desingularization.SemistableReduction.TerminalPresentations.SemistableModels.LogBlowupProperties.normalizedBlowupCompEq g.vE hE)
    hV hI hIc hVv h𝔨 h𝔨c hXl hIl hVl h𝔨l

theorem semistableCondition_of_localCondition (h : LevelExtensionExists.{u}) : SemistableReductionOfGoodModelOfRefinement.{u} :=
  condition_of_level_ideal_conditions reductionLevel (unitIdeal_of_localCondition h) memOfHorizontalMemNormalizedBlowup

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
