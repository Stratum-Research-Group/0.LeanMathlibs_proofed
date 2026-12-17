import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.SemistableReductionInputs
import Desingularization.SemistableReduction.LocalDominatingModels.RoundDecreasingCodim
import Desingularization.SemistableReduction.LocalDominatingModels.ModelOnAnnulus
import Desingularization.SemistableReduction.LocalDominatingModels.LocalRefinement
namespace Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
theorem SemistableReductionInputs.existsRoundDecreasingCodim (E : SemistableReductionInputs k) : ExistsRoundDecreasingCodim k := Desingularization.SemistableReduction.Cubes.existsRoundDecreasingCodim E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.familyProperties
theorem SemistableReductionInputs.existsModelOnAnnulusOfLowerCodim (E : SemistableReductionInputs k) : ExistsModelOnAnnulusOfLowerCodim k :=
  existsModelOnAnnulusOfLowerCodim_of_existsRoundDecreasingCodim E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.pointwiseRelativeExtensionOfUniform E.existsSliceAtWallPoint E.existsRoundDecreasingCodim E.roundTubeDescription E.roundExtendsToCube E.existsLambdaRadius (existsOneVariableCube_of_cubeFamily E.cubeFamilyProperties)
theorem localRefinementUpToDim_of_semistableReductionInputs (E : SemistableReductionInputs k) (h5 : ExistsRefinementOfSmallerCodim k) (n : ℕ) (h6 : HasLocalDominatingModelsUpToDim k n) (h7 : ExistsLocalRadiusModelUpToDim k n) : LocalRefinementUpToDim k n :=
  localRefinementUpToDim E.localAlgebraInputs E.cubeFamilyProperties E.normCalculus E.existsCubeSystem E.codDim E.abhyankarInequalityForAllFrames E.existsPatchOnSliceForAllFrames (E.existsPatchingFamilyOfLowerCodim E.existsRoundDecreasingCodim) E.existsModelOnAnnulusOfLowerCodim h5 n h6 h7
end Desingularization.SemistableReduction.Cubes
