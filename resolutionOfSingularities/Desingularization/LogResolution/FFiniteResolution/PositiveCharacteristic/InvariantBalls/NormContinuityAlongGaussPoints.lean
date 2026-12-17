import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.FiniteCenters
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AlgebraicIndependentEvaluation
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem normContinuousAlongGaussPoints_of_gaussPointsOfCubes (hL : BallAppending.CommutativeAlgebraHypotheses k) (hGC : GaussPointsOfCubes k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) : NormContinuousAlongGaussPoints k := by
  intro A B i ι _ v N hcube η hη ζ S hG
  refine ⟨?_, ?_⟩
  · intro J hJ
    exact NormContinuousAlongGaussPoints.continuousOn_idealNorm_radiusBox hL hGC A B i ι v N hcube η hη ζ hG J hJ
  · intro s hs
    exact NormContinuousAlongGaussPoints.finite_setOf_isCenterOnModel_radiusBox hL hCubeGradingCharacterization A B i ι v N hcube η hη ζ hG s hs

theorem cubeUniqueUpToRelabelling_of_cubeGradingCharacterization (hL : BallAppending.CommutativeAlgebraHypotheses k) (hPowerSeriesHomExtensionLaws : BallFamilies.PowerSeriesHomExtensionLaws k) (hCubeGradingCharacterization : BallFamilies.CubeGradingCharacterization k) : CubeUniqueUpToRelabelling k := by
  intro A B i ι _ v N hcube B' i' ι' _ v' e hcube'
  obtain ⟨κ, hi, hv⟩ :=
    NormContinuousAlongGaussPoints.exists_algEquiv_of_algebraicIndependent i v i' v' e hcube.indep hcube.gen hcube'.indep hcube'.gen
  have hF := NormContinuousAlongGaussPoints.framesCorrespond_of_isCube hL hCubeGradingCharacterization hcube κ e hcube' hi hv
  refine ⟨κ, hi, hv, ?_⟩
  intro s hs
  refine ⟨NormContinuousAlongGaussPoints.mapIdeal κ s, NormContinuousAlongGaussPoints.isStable_mapIdeal hL hPowerSeriesHomExtensionLaws hCubeGradingCharacterization hcube κ e hcube' hi hv hs, ?_⟩
  intro ζ ζ' h hsa
  exact NormContinuousAlongGaussPoints.isInvariantUnderUnitBall_mapIdeal hL κ hF h hsa

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
