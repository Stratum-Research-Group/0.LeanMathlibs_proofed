import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculusOfCubes
import Desingularization.SemistableReduction.LocalDominatingModels.CubeSystems
import Desingularization.SemistableReduction.LocalDominatingModels.CubeOfEmpty
import Desingularization.SemistableReduction.LocalDominatingModels.CubeCancellation
import Desingularization.SemistableReduction.LocalDominatingModels.ExistenceOfLocalizations
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizationProperties
import Desingularization.SemistableReduction.LocalDominatingModels.TorusWeightMonomiality
import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseRelativeExtension
import Desingularization.SemistableReduction.LocalDominatingModels.SlicingFromNormCalculus
import Desingularization.SemistableReduction.LocalDominatingModels.PatchOnSliceForAllFrames
import Desingularization.SemistableReduction.LocalDominatingModels.RoundTubeDescription
import Desingularization.SemistableReduction.LocalDominatingModels.RoundCentersAgree
import Desingularization.SemistableReduction.LocalDominatingModels.RoundExtendsToCube
import Desingularization.SemistableReduction.LocalDominatingModels.RoundTransportsToOverlap
import Desingularization.SemistableReduction.LocalDominatingModels.GammaRadius
import Desingularization.SemistableReduction.LocalDominatingModels.LambdaRadius
import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseOrderReductionInduction
import Desingularization.SemistableReduction.LocalDominatingModels.PatchingFamilyFromOrderReduction
import Desingularization.SemistableReduction.LocalDominatingModels.OneVariableCube
import Desingularization.SemistableReduction.LocalDominatingModels.AbhyankarInequalityForAllFrames
namespace Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
structure SemistableReductionInputs : Prop where
  localAlgebraInputs : LocalAlgebraInputs k
  familyProperties : FamilyResults k
  cubeEx : ExistsCube k
  cubeProperties : CubeProperties k
  cubeGood : CubePreservesGood k
  torify : ExistsWallTorification k
  quot : ExistsWallQuotient k
  cod0 : DetectsOfCodimZero k
  ballEx : ExistsBallFamilyExtension k
  ballCod : BallFamilyCodimLE k
  ballDn : BallFamilyHasseNormLE k
  diffExt : BallFamilies.ExistsStableIdealNormEq k
  liftCod : BallFamilies.CodimLEOfDominatingModel k
  qPull : BallFamilies.CubePullbackIdeals k
  cubeBlowupLiesOverBlowup : BallFamilies.CubeBlowupLiesOverBlowup k
  codDim : CodimLeDimAddRank k
variable {k}
namespace SemistableReductionInputs
variable (E : SemistableReductionInputs k)
include E
theorem cubeFamilyProperties : CubeTorusBallProperties k :=
  ⟨E.cubeEx, E.cubeProperties, E.cubeGood, torusWeightIsMonomial_of_cubeProperties E.localAlgebraInputs E.familyProperties E.cubeProperties E.cubeBlowupLiesOverBlowup, E.torify, E.quot,
    existsLocalization E.localAlgebraInputs E.familyProperties, localizationProperties_of_familyResults E.localAlgebraInputs E.familyProperties E.liftCod, E.cod0, E.ballEx, E.ballCod, E.ballDn⟩
theorem normCalculus : NormCalculus k := normCalculus_of_cubeProperties E.localAlgebraInputs E.familyProperties E.cubeProperties E.cubeGood E.qPull
theorem existsCubeSystem : ExistsCubeSystem k := existsCubeSystem_of_cubeOfEmpty E.cubeFamilyProperties (cubeOfEmpty E.localAlgebraInputs E.familyProperties) (isCubeOfComp_of_familyResults E.localAlgebraInputs E.familyProperties)
theorem pointwiseRelativeExtensionOfUniform : PointwiseRelativeExtensionOfUniform k := Desingularization.SemistableReduction.Cubes.pointwiseRelativeExtensionOfUniform E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus
theorem existsSimultaneousSlices : ExistsSimultaneousSlices k := slicing_of_normCalculus E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus
theorem existsSliceAtWallPoint : ExistsSliceAtWallPoint k := slicingBound_of_slicing E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.existsSimultaneousSlices
theorem existsPatchOnSliceForAllFrames : ExistsPatchOnSliceForAllFrames k := existsPatchOnSliceForAllFrames_of_existsSimultaneousSlices E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.existsSimultaneousSlices
theorem roundTubeDescription : RoundTubeDescription k := roundTubeDescription_of_cubeTorusBallProperties E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus
theorem roundExtendsToCube : RoundExtendsToCube k := roundExtendsToCube_of_roundTubeDescription E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.roundTubeDescription
theorem existsLambdaRadius : ExistsLambdaRadius k := existsLambdaRadius_of_existsStableIdealNormEq E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.familyProperties E.diffExt
theorem abhyankarInequalityForAllFrames : AbhyankarInequalityForAllFrames k := abhyankarInequalityForAllFrames_of_localAlgebraInputs E.localAlgebraInputs E.normCalculus
theorem existsPatchingFamilyOfLowerCodim (h : ExistsRoundDecreasingCodim k) : ExistsPatchingFamilyOfLowerCodim k :=
  forall_of_pointwiseOrderReductionInduction E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus (pointwiseOrderReductionInduction_of_exists_round_and_cube E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.pointwiseRelativeExtensionOfUniform E.existsSimultaneousSlices h E.roundTubeDescription E.roundExtendsToCube
    (roundTransportsToOverlap_of_familyResults E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.familyProperties) (roundCentersAgreeOfSameRadius_of_normCalculus E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus)
    (existsGammaRadius E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.familyProperties E.diffExt) (existsOneVariableCube_of_cubeFamily E.cubeFamilyProperties))
end SemistableReductionInputs
end Desingularization.SemistableReduction.Cubes
