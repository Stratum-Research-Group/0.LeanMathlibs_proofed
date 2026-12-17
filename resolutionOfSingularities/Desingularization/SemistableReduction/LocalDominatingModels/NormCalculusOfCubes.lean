import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.Patching.TaylorDerivNormBallSup
import Desingularization.SemistableReduction.Patching.LogOrderBound
import Desingularization.SemistableReduction.Patching.TaylorNormNumerical
import Desingularization.SemistableReduction.Patching.GaussPointOfBall
import Desingularization.SemistableReduction.Patching.LogBlowupPointLaws
import Desingularization.SemistableReduction.Patching.CentersAndPrincipality
import Desingularization.SemistableReduction.Patching.LogRefinement
import Desingularization.SemistableReduction.Patching.BoundaryIdealPowers
import Desingularization.SemistableReduction.Patching.PullAlongCube
namespace Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
theorem normCalculus_of_cubeProperties (L : LocalAlgebraInputs k) (FC : FamilyResults k) (h1 : CubeProperties k) (h2 : CubePreservesGood k) (hQ : BallFamilies.CubePullbackIdeals k) : NormCalculus k :=
  have T := taylorMapComputesDerivNormAndBallSup_of_localAlgebraInputs L FC
  have D := taylorNormNumericalProperties_of_taylorMap L FC T
  have Cf := centerPrincipalityOpennessProperties L
  have Bp := gaussPointOfBallExists_of_taylorNormNumericalProperties L FC T D
  have Lb := localLogBlowupProperties_of_taylorNormNumericalProperties L FC T D Cf
  have Q := isAdmissibleIdeal_pullAlong_of_isCube L h1 hQ
  ⟨T, D, logOrderBoundedOnGoodLocus_of_familyResults L FC, Bp, Lb, Cf,
    ⟨exists_isLogRefinement_isPrincipalAtCenter L D Cf Lb, exists_isLogRefinement_common_center L D Cf Lb, modelBoundsTaylorNorm_trans L D Cf Lb, maxDerivNorm_ballSup_eq_of_boundsMutually L D Cf Lb,
      modelBoundsTaylorNorm_mul_add_pow L D Cf Bp h1 h2, exists_modelBoundsTaylorNorm_iff_idealNorm_eq L D Cf Bp h1 h2, isStable_one_boundaryIdeal_mul_add_pow L D Cf Bp h1 h2,
      modelBoundsTaylorNorm_pullback_iff_of_restriction L D Cf Bp h1 h2 Q⟩⟩
end Desingularization.SemistableReduction.Cubes
