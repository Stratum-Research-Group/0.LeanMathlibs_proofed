import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightOfComponent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsGradingByPowers : ExistsGradingByPowers vk := by
  intro A B i μ N hc
  have hμ : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  refine ⟨MuPowerGradings.muPowerGrading i μ hμ hc.gen, MuPowerGradings.muPowerGrading_component i μ hμ hc.gen, ?_⟩
  intro L x hx
  exact MuPowerGradings.exists_hasWeight_of_mem_component A B i μ N hc L x hx
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
