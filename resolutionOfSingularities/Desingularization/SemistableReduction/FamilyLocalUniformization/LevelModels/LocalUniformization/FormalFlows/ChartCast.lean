import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartCastLemmas
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartTransport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExpansionCoeffUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace IntegralFlowCoeffs

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem reflTransGen_isToricRefinement_chartCast {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) {C C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁}
    (hc : Relation.ReflTransGen Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsToricRefinement C C') :
    Relation.ReflTransGen Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsToricRefinement (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C') := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def]
  subst h
  exact hc

theorem subst_eq_chartCast {F₁ F₂ : IntermediateField k Ω} (h : F₁ = F₂) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F₁) :
    h ▸ C = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast h C := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.chartCast_def]

end IntegralFlowCoeffs
end PushedValuationInduction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
