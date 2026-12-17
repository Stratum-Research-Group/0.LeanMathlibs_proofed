import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem codimBoundBlowupAndGoodLocus_of_codimLEStableUnderBlowup (ha : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CodimLEStableUnderBlowup vk) (hb : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.OneMemOfCodimZeroMonomialIdeal vk) (hc : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CodimZeroOfUnitRadius vk) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.CodimBoundBlowupAndGoodLocus vk := by
  intro K _ _ j F W V c hW hV hI w hw
  exact ⟨ha K j F W V c hW hV hI w hw, hb K j F W V c hW hV hI w hw, hc K j F W V c hW hV hI w hw⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
