import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroupAlgebraFractionMap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.EvaluationAlongSection
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussNormGroupAlgebra
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AdditiveSystemPiExpansion
import Desingularization.LogResolution.SphericallyCompleteFields.UnramifiedFrameOfWound
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalPBasisCoordinates
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalityUnderIsometry
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PthPowerSpanMembership
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussNormRatFunc
import Desingularization.LogResolution.FFiniteResolution.GroundChange.MonomialOrthogonalGaussSection
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussSectionNormEstimates
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GroundFieldPBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PPowerSpan
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AdmissibleRadii
import Desingularization.LogResolution.FFiniteResolution.GroundChange.BoundedDegreeLiftOfReduction
import Desingularization.LogResolution.FFiniteResolution.GroundChange.DenseAdjoin
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaloisIsometricExtension
import Desingularization.LogResolution.FFiniteResolution.GroundChange.WoundCompleteTargetsWindow
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameValues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClopenDiagonalNeighborhood
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IsometryFixesRelationCoeffs
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SubstTaylorHom
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairsTrivialNorm
import Desingularization.LogResolution.FFiniteResolution.GroundChange.NotWoundCharP
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem existsClosedSeparableSimpleExtensionPairs_of_charP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : ExistsClosedSeparableSimpleExtensionPairs k p :=
  existsClosedSeparableSimpleExtensionPairs_of_gaussVariable (k := k) (p := p) (charPBigField (k := k) (p := p)) (existsScaledOrthonormalPBasis (k := k) (p := p))
    (frameValsAndKernelEqIdeal (k := k) (p := p)) (kappaImage_subset_coeffField (k := k) (p := p)) (existsGaussVariable (k := k) (p := p))
    (triviallyNormedHasOrthonormalPBasis (k := k) (p := p)) isometricEmbeddingPair_extends_gauss (movingWindowOfIsWoundCompleteTargets p) (clopenNbhdDiagonalFiniteNontrivialBase_of_prime p)
    (anchorsEqOfClosePIndepValues (p := p)) (orthonormalXZeroEqOneOfIsometry p) galoisAutomorphismExtendsIsometrically

theorem notWoundOfNoRemoved_of_existsGaussLayoutIndependentValues (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hX : ExistsGaussLayoutIndependentValues k p) :
    NotWoundOfNoRemoved k p := by
  have hO : NormalizedPBasisOrthonormalInSectionClosure.{u} p := OrthogonalPBasisSphericallyComplete.normalizedPBasisOrthonormalInSectionClosure (p := p)
  have hTO : IsOrthoPBasisBaseGenerators k p := isOrthoPBasisBaseGenerators (k := k) (p := p)
  have hResidueValueBasis : ExistsResidueValueBasisOfOrthogonalMonomials.{u} p := existsResidueValueBasisOfOrthogonalMonomials p
  have hFI : UnitriangularApproxOfPairWeightedBounds.{u} p := unitriangularApproxOfPairWeightedBounds (p := p) hO
  exact notWoundOfNoRemoved_of_existsTriangularApproxInClosureSup k p LinearSubstitutionUnitNorm.existsSectionOfIsAlgClosed
    (existsSeparableSubfieldPairCondition_of_closedSimpleExt (k := k) (p := p) (existsClosedSeparableSimpleExtensionPairs_of_charP k p))
    (separableExtensionHasOrthoPBasis_of_isOrthoPBasis (k := k) (p := p) hTO)
    (gaussSectionAndNormFormula_of_gaussSectionOfResidueIndependent (k := k) (p := p) (gaussSection_of_residueIndependent p) hResidueValueBasis hFI hTO hX (residueAlgIndependentNormalizedGenerators (k := k) (p := p)))
    (existsTriangularApproxInClosureSup_of_residueValueBasis (k := k) (p := p) (charPBigField (k := k) (p := p)) hTO hResidueValueBasis hX (memOfInvariantUnderEmbeddingPairs (p := p) hO)
      (existsBoundedDegreeLiftOfReducedIdeal (k := k) (p := p)) hFI WeightedLowerTriangularApproximation.weightedFrameLimitExists GaussNormGroupAlgebra.existsGaussSectionExtension (OrthogonalPBasisSphericallyComplete.orthogonalPBasisOfSphericallyCompleteImmediate (p := p)) hO
      OrthogonalPBasisSphericallyComplete.immediateSectionClosureCompositum (distLtOneOfAdditiveSystemCompositumClosureOfGauss p) Desingularization.LogResolution.AdditivePolynomials.woundFrameDescentImmediate Desingularization.LogResolution.AdditivePolynomials.existsAmalgamationOrthoPBasis Desingularization.LogResolution.AdditivePolynomials.woundnessTransfer OrthogonalPBasisSphericallyComplete.frameReductionDiagonalMulEq)
    (noLowerTriangularFrameNearOfGaussCompositumClosure k p)

theorem notWoundAtLastCoordinate_of_existsGaussLayoutValues (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hX : ExistsGaussLayoutIndependentValues k p) :
    NotWoundAtLastCoordinate k p :=
  notWoundAtLastCoordinate_of_removed k p (notWoundOfRemovedPos_of_charP k p) (notWoundOfNoRemoved_of_existsGaussLayoutIndependentValues k p hX)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
