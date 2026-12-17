import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureFromIdealNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem equalNormsImplyEqualIntegralClosure (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hVT : ValuativeTest vk) (hN : NormalizedBlowupProperties vk)
    (hN2 : NormalizedBlowupUniversalProperty vk) (hPt : ValuationPointProperties vk) : GlobalPrincipalization.EqualNormsImplyEqualIntegralClosure vk :=
  fun _ _ _ _ _ _ _ _ _ hW hA hIi hJi hn => integralClosureIdeal_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hW hA hIi hJi hn

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
