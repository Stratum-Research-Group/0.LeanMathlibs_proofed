import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.StablePullbackIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubePullbackStableIdeals (hCubePointOverUniquePoint : CubePointLiesOverUniquePoint vk) (hQP : CubePullbackIdeals vk) (hF : ChainProperties vk) (hK : CoeffPreservationProperties vk) (hB : SpecLocalizationProperties vk) (hId : IdealSheafProperties vk)
    (hIc : IntegralClosureOfIdealProperties vk) : CubePullbackStableIdeals vk := by
  intro A B i ι _ v N hc
  refine ⟨fun J hJ => CubePullbackStableIdeals.isStableIdeal_pullbackIdeal hCubePointOverUniquePoint hQP hF hK hId hIc hc J hJ,
    fun J hJ hJc => CubePullbackStableIdeals.isCoherentIdealSheaf_and_isCosupportedIn_pullbackIdeal hQP hc J hJ hJc, fun a => ?_⟩
  exact ⟨CubePullbackStableIdeals.isStableIdeal_principalIdeal_cubeVariable hCubePointOverUniquePoint hF hK hB hId hIc hc a, fun R' hR' => CubePullbackStableIdeals.cubeVariable_mem_monomials hCubePointOverUniquePoint hc a R' hR'⟩
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
