import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculusOfCubes
import Desingularization.FunctorialResolution.BlockChains.Patching.BoundaryIdealPowers
import Desingularization.FunctorialResolution.BlockChains.Patching.CentersAndPrincipality
import Desingularization.FunctorialResolution.BlockChains.Patching.GaussPointOfBall
import Desingularization.FunctorialResolution.BlockChains.Patching.LogBlowupPointLaws
import Desingularization.FunctorialResolution.BlockChains.Patching.LogOrderBound
import Desingularization.FunctorialResolution.BlockChains.Patching.PullAlongCube
import Desingularization.FunctorialResolution.BlockChains.Patching.TaylorNormNumerical
namespace Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.normCalculus_of_cubeProperties (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubePreservesGood k) (hQ : BallFamilies.CubePullbackIdeals k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k :=
  have T := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.taylorMapComputesDerivNormAndBallSup_of_localAlgebraInputs L FC
  have D := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.taylorNormNumericalProperties_of_taylorMap L FC T
  have Cf := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.centerPrincipalityOpennessProperties L
  have Bp := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gaussPointOfBallExists_of_taylorNormNumericalProperties L FC T D
  have Lb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.localLogBlowupProperties_of_taylorNormNumericalProperties L FC T D Cf
  have Q := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isAdmissibleIdeal_pullAlong_of_isCube L h1 hQ
  ⟨T, D, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.logOrderBoundedOnGoodLocus_of_familyResults L FC, Bp, Lb, Cf,
    ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.exists_isLogRefinement_isPrincipalAtCenter L D Cf Lb, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.exists_isLogRefinement_common_center L D Cf Lb, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.modelBoundsTaylorNorm_trans L D Cf Lb, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.maxDerivNorm_ballSup_eq_of_boundsMutually L D Cf Lb,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.modelBoundsTaylorNorm_mul_add_pow L D Cf Bp h1 h2, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.exists_modelBoundsTaylorNorm_iff_idealNorm_eq L D Cf Bp h1 h2, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.isStable_one_boundaryIdeal_mul_add_pow L D Cf Bp h1 h2,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.modelBoundsTaylorNorm_pullback_iff_of_restriction L D Cf Bp h1 h2 Q⟩⟩
end Desingularization.SemistableReduction.Cubes
