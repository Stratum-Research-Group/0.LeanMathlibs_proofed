import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.FiniteModelCenters
import Desingularization.SemistableReduction.PolydiscInvariance.AlgebraicIndependentPresentation
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem continuousNormsFiniteCenters_of_cubeGaussPoints (hL : Cubes.LocalAlgebraInputs k) (hGC : CubeGaussPoints k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) : GaussNormsContinuousAndCentersFinite k := by
  intro A B i ι _ v N hcube η hη ζ S hG
  refine ⟨?_, ?_⟩
  · intro J hJ
    exact GaussNormsContinuousAndCentersFinite.continuousOn_idealNorm_radiusBox hL hGC A B i ι v N hcube η hη ζ hG J hJ
  · intro s hs
    exact GaussNormsContinuousAndCentersFinite.finite_setOf_isModelCenter_radiusBox hL hCubeGradingDetermined A B i ι v N hcube η hη ζ hG s hs

theorem cubeRelabelling_of_cubeGradingDetermined (hL : Cubes.LocalAlgebraInputs k) (hDeformationExtensionProperties : BallFamilies.DeformationExtensionProperties k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) : CubeRelabelling k := by
  intro A B i ι _ v N hcube B' i' ι' _ v' e hcube'
  obtain ⟨κ, hi, hv⟩ :=
    GaussNormsContinuousAndCentersFinite.exists_algEquiv_of_algebraicIndependent_adjoin_eq_top i v i' v' e hcube.indep hcube.gen hcube'.indep hcube'.gen
  have hF := GaussNormsContinuousAndCentersFinite.framesCorrespond_of_isCube hL hCubeGradingDetermined hcube κ e hcube' hi hv
  refine ⟨κ, hi, hv, ?_⟩
  intro s hs
  refine ⟨GaussNormsContinuousAndCentersFinite.mapIdeal κ s, GaussNormsContinuousAndCentersFinite.isStable_mapIdeal hL hDeformationExtensionProperties hCubeGradingDetermined hcube κ e hcube' hi hv hs, ?_⟩
  intro ζ ζ' h hsa
  exact GaussNormsContinuousAndCentersFinite.isInvariantUnderUnitBall_mapIdeal hL κ hF h hsa

end Desingularization.SemistableReduction.CubeTranslations
