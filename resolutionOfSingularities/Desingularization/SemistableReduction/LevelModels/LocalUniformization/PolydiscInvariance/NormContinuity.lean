import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FiniteCentersOnModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgEquivOfAlgebraicIndependent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem normsContinuousAlongGaussPoints_of_gaussPointsOfCubes (hL : CubeTowers.AlgebraicLemmas vk) (hGC : GaussPointsOfCubes vk) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) : NormsContinuousAlongGaussPoints vk := by
  intro A B i ι _ v N hcube η hη ζ S hG
  refine ⟨?_, ?_⟩
  · intro J hJ
    exact NormsContinuousAlongGaussPoints.continuousOn_idealNorm_radiusBox hL hGC A B i ι v N hcube η hη ζ hG J hJ
  · intro s hs
    exact NormsContinuousAlongGaussPoints.finite_setOf_isCenterOnModel_radiusBox hL hCubeGradingDetermined A B i ι v N hcube η hη ζ hG s hs

theorem cubeUniqueUpToRelabelling_of_cubeGradingDetermined (hL : CubeTowers.AlgebraicLemmas vk) (hPowerSeriesExtensionProperties : BallFamilies.PowerSeriesExtensionProperties vk) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined vk) : CubeUniqueUpToRelabelling vk := by
  intro A B i ι _ v N hcube B' i' ι' _ v' e hcube'
  obtain ⟨κ, hi, hv⟩ :=
    NormsContinuousAlongGaussPoints.exists_algEquiv_of_algebraicIndependent_of_adjoin_eq_top i v i' v' e hcube.indep hcube.gen hcube'.indep hcube'.gen
  have hF := NormsContinuousAlongGaussPoints.framesCorrespond_of_isCube hL hCubeGradingDetermined hcube κ e hcube' hi hv
  refine ⟨κ, hi, hv, ?_⟩
  intro s hs
  refine ⟨NormsContinuousAlongGaussPoints.mapIdeal κ s, NormsContinuousAlongGaussPoints.isStableIdeal_mapIdeal hL hPowerSeriesExtensionProperties hCubeGradingDetermined hcube κ e hcube' hi hv hs, ?_⟩
  intro ζ ζ' h hsa
  exact NormsContinuousAlongGaussPoints.isInvariantUnderUnitBalls_mapIdeal hL κ hF h hsa

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
