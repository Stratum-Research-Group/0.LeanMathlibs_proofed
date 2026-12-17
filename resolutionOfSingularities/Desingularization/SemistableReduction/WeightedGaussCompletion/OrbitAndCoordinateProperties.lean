import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.WeightedGaussCompletion.FrameInvarianceProperties
import Desingularization.SemistableReduction.WeightedGaussCompletion.NotWoundAtEnd
import Desingularization.SemistableReduction.WeightedGaussCompletion.NormalizedCoordinates
import Desingularization.SemistableReduction.WeightedGaussCompletion.NonconstantIntegralClass
import Desingularization.SemistableReduction.WeightedGaussCompletion.FiniteResiduesOfOrbit
import Desingularization.SemistableReduction.WeightedGaussCompletion.ReductionConstant
import Desingularization.SemistableReduction.WeightedGaussCompletion.GenericPointsReachable
import Desingularization.SemistableReduction.OrthonormalFrames.TaylorPoints
import Desingularization.SemistableReduction.OrthonormalFrames.TensorIsometry
import Desingularization.SemistableReduction.TaylorPolydiscs.ReductionInputs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FiniteBestApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem normalizedCoordsOrthonormalPBasis : NormalizedCoordsOrthonormalPBasis k p :=
  normalizedCoordsOrthonormalPBasis_of_tensorIsometric AffinoidFrames.tensorIsometric

theorem genericPointsReachable : GenericPointsReachable k p :=
  genericPointsReachable_of_isometryExtends UniversalPolydiscs.FlatLevelCriteria.isometryExtends existsBestApproximation existsTaylorMap
    (AffinoidFrames.restrictionIsometric_of_existsUniqueTaylorMap (UniversalPolydiscs.FlatLevelCriteria.existsUniqueTaylorMap p))

theorem notWoundAtEnd_of_finiteOrbitsOnResidueClasses (h3 : UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (hF : FiniteOrbitsOnResidueClasses.{u} p) (hG : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) :
    AffinoidFrames.NotWoundAtEnd k p := by
  have hS : NormalizedCoordsOrthonormalPBasis k p := normalizedCoordsOrthonormalPBasis
  have hT : GenericPointsReachable k p := genericPointsReachable
  exact notWoundAtEnd_of_finiteResiduesOfOrbit (existsNonconstantIntegralClass_of_reductionConstant (reductionConstant_of_existsFrameOverEtaleExtension h3) hS)
    (finiteResiduesOfOrbit_of_charP hF hS isWoundInvariance hG existsBestApproximation) hT

end Desingularization.SemistableReduction.AdditivePolynomials
