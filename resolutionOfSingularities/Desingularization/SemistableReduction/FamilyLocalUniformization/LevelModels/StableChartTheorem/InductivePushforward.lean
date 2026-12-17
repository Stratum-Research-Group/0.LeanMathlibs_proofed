import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.HahnFieldTowerExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.FormalFlows.InductionDatum
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.FormalFlows.StabilizingGaussExtension
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction

theorem atHahnField_etaInduction : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.EtaOfBaseAndCoordinateLines := by
  intro kk _ _ gr κ _ _ _ _ p _ _ hrk hH
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.existsInductionDatumAtPushedValuation_of_flowExtension gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank.atHahnField_divisorOfMonomialIsMonomial kk gr κ p hrk hH)

theorem inductivePushforward_of_familyExtension (hFE : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.AtHahnField.{u} @Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InductionOnCorank.OutputOfInductionOnCorank.{u} := by
  intro hBall hBack kk _ _ gr κ _ _ _ _ p₀ _ _ hrk hH hTP hExistsInductionDatum hLM hOB hTA hBA hTo hCK hFlowExtendsToGauss hAF hTE c hrec p _ hcp _ _ _ hB K₀ j T N a n St t₀ j₀
    sd hS hc M g A Ψ hC
  have h0 : CharP gr.Eb p₀ := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p₀
  obtain rfl : p = p₀ := CharP.eq gr.Eb hcp h0
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.hasStabilizingGaussExtension_of_flowConfiguration gr hBall hBack p hrk hH (hFE kk gr κ p hrk hH) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank.atHahnField_divisorOfMonomialIsMonomial kk gr κ p hrk hH) hTP hExistsInductionDatum hLM hOB hTA hBA hTo hCK hFlowExtendsToGauss hAF hTE hrec hB St t₀ j₀ sd hS hc hC

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.InductionOnCorank
