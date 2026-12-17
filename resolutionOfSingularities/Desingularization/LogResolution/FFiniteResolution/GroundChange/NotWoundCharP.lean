import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameValues
import Desingularization.LogResolution.FFiniteResolution.GroundChange.BigFieldGaussExtension
import Desingularization.LogResolution.FFiniteResolution.GroundChange.GaussNormLowerBound
import Desingularization.LogResolution.FFiniteResolution.GroundChange.IsometricPairMovingGaussElement
import Desingularization.LogResolution.FFiniteResolution.GroundChange.LowerTriangularEmbeddingEstimate
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationCoeffTensor
import Desingularization.LogResolution.FFiniteResolution.GroundChange.WoundCompleteTargetsWindow
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AdmissibleRadii
import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthonormalityUnderIsometry
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ResidueFieldFiniteOverGauss
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClopenDiagonalNeighborhood
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

theorem separablePairAgreementDiagonalNormalized (p : ℕ) [Fact p.Prime] : SeparablePairAgreementDiagonalNormalized.{u} p :=
  separablePairAgreementDiagonalNormalized_of_algClosed (p := p) Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed (movingWindowOfIsWoundCompleteTargets p) (clopenNbhdDiagonalFiniteNontrivialBase_of_prime p)

theorem notWoundOfRemovedPos_of_charP (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] : NotWoundOfRemovedPos k p := by
  have hStg := charPBigField k p
  have hExistsGaussExtension := existsGaussExtensionInBigField_of_charPBigField (k := k) (p := p) hStg (gaussNormLowerBoundOverSubground (k := k) (p := p))
  have hRelationGap := relationGapHypotheses_of_isPBasisOfOrthonormal k p (isPBasisOfOrthonormal p)
  exact notWoundOfRemovedPos_of_anchorsEqOfClosePIndepValues (k := k) (p := p) hStg (numVarPBasisEq (k := k) (p := p)) (existsOrthoPBasisScaling k p)
    hRelationGap hExistsGaussExtension existsIsometricPairMovingGaussElement (norm_anchorValue_diff_le_radius (k := k) (p := p)) (separablePairAgreementDiagonalNormalized p)
    (anchorsEqOfClosePIndepValues p) (orthonormalXZeroEqOneOfIsometry p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
