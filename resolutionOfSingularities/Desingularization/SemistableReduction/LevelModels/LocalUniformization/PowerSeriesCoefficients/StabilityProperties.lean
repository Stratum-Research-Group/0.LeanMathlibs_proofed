import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StrictStability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StableHull
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem stabilityProperties (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (hT : TorusPresentationProperties vk) (hK : CoeffPreservationProperties vk)
    (hA : CoeffSpanProperties vk) (hC : ChainProperties vk) (hM : ModelProperties vk) (hCG : ExtendByClosureProperties vk)
    (hL : CoeffSpanFGOfFiniteLevel vk) : StabilityProperties vk :=
  ⟨StrictlyStableIdeals.isStrictlyStable_iff vk hT hIc, StrictlyStableIdeals.isStrictlyStable_integralClosureIdeal_of_isStable vk hT hB hV hK hI hIc, StrictlyStableIdeals.isStable_idealAdd_idealMul_idealPow vk hK hI hIc, StrictlyStableIdeals.isStable_pullback vk hB hV hK hI hIc,
    StrictlyStableIdeals.isStrictlyStable_extendFrom vk hB hV hC hCG, StrictlyStableIdeals.isMember_of_le vk hB, StableHull.exists_minimal_isStrictlyStable_superset vk hB hV hI hA hC hL, StableHull.isInvariantPoint_iff_exists_isStrictlyStable vk hB hV hI hA hC hL hK,
    StableHull.isInvariantPoint_of_radical_eq_nonunitsIn vk hB hV hI hIc hT hK hC, StableHull.exists_isStrictlyStable_radical_eq_complementIdeal vk hB hV hI hA hT hK hC hL, StableHull.one_mem_of_isGenericTranslate vk hB hV hI hIc hT,
    StableHull.isPrincipalAt_of_isGenericTranslate vk hV hI hK hC, StrictlyStableIdeals.isStrictlyStable_of_isMonomialIdeal vk hV hK hM hC⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
