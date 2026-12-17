import Desingularization.SemistableReduction.PolydiscInvariance.ContinuousNormsFiniteCenters
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.StableIdealTransport
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.continuousNormsFiniteCenters_of_cubeGaussPoints (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite k := by
  intro A B i ι _ v N hcube η hη ζ S hG
  refine ⟨?_, ?_⟩
  · intro J hJ
    exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.continuousOn_idealNorm_radiusBox hL hGC A B i ι v N hcube η hη ζ hG J hJ
  · intro s hs
    exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.finite_setOf_isModelCenter_radiusBox hL hCubeGradingDetermined A B i ι v N hcube η hη ζ hG s hs

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.cubeRelabelling_of_cubeGradingDetermined (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hDeformationExtensionProperties : BallFamilies.DeformationExtensionProperties k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeRelabelling k := by
  intro A B i ι _ v N hcube B' i' ι' _ v' e hcube'
  obtain ⟨κ, hi, hv⟩ :=
    GaussNormsContinuousAndCentersFinite.exists_algEquiv_of_algebraicIndependent_adjoin_eq_top i v i' v' e hcube.indep hcube.gen hcube'.indep hcube'.gen
  have hF := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.framesCorrespond_of_isCube hL hCubeGradingDetermined hcube κ e hcube' hi hv
  refine ⟨κ, hi, hv, ?_⟩
  intro s hs
  refine ⟨GaussNormsContinuousAndCentersFinite.mapIdeal κ s, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isStable_mapIdeal hL hDeformationExtensionProperties hCubeGradingDetermined hcube κ e hcube' hi hv hs, ?_⟩
  intro ζ ζ' h hsa
  exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isInvariantUnderUnitBall_mapIdeal hL κ hF h hsa

end Desingularization.SemistableReduction.CubeTranslations
