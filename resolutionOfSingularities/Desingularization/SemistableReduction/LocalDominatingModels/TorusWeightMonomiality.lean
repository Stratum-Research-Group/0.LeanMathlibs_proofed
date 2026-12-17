import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.HomogeneousMonomialsOfCubes
namespace Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem torusWeightIsMonomial_of_cubeProperties (L : LocalAlgebraInputs k) (FC : FamilyResults k) (h : CubeProperties k) (hCubeBlowupLiesOverBlowup : BallFamilies.CubeBlowupLiesOverBlowup k) : TorusWeightIsMonomial k :=
  TorusWeightIsMonomial.torusWeightIsMonomial_of_isLocalizationOfHomogeneousMonomials L (TorusWeightIsMonomial.isLocalizationOfHomogeneousMonomials_of_cubeProperties L h hCubeBlowupLiesOverBlowup)

end Desingularization.SemistableReduction.Cubes
