import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.TaylorDerivativeNorm
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LogOrderBound
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LogOrderNumericalProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.GaussPointOfBall
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LogBlowupProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.CenterProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LogRefinementCommonCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.DominationOfIdealOperations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.AdmissiblePullbackOnCube
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
theorem orderCalculus_of_cubeProperties (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (h1 : CubeProperties k) (h2 : CubePreservesLogRegular k) (hQ : BallFamilies.CubePullbackIdeals k) : OrderCalculus k :=
  have T := derivNormAndBallSupViaTaylor_of_familyHypotheses L FC
  have D := logOrderNumericalProperties_of_derivNormAndBallSupViaTaylor L FC T
  have Cf := centerProperties L
  have Bp := existsGaussPointOfBall_of_familyHypotheses L FC T D
  have Lb := logBlowupProperties_of_familyHypotheses L FC T D Cf
  ⟨T, D, logOrderEventuallyEqBound_of_familyHypotheses L FC, Bp, Lb, Cf,
    ⟨exists_isLogRefinement_isPrincipalAtCenter L D Cf Lb, exists_isLogRefinement_common_center L D Cf Lb, isDominatedAt_trans L D Cf Lb, maxDerivNorm_ballSup_eq_of_isEquivalentAt L D Cf Lb,
      isDominatedAt_mulIdeal_addIdeal_powIdeal L D Cf Bp h1 h2, exists_isDominatedAt_iff_idealNorm_eq L D Cf Bp h1 h2, isStable_oneIdeal_boundaryIdeal_mulIdeal_addIdeal L D Cf Bp h1 h2,
      isDominatedAt_pullbackIdeal_iff_of_isCube L D Cf Bp h1 h2 (isAdmissibleIdeal_pullbackIdeal_of_isCube L h1 hQ)⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
