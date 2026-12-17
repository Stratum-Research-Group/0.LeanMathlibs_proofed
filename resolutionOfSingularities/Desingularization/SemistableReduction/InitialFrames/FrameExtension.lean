import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.OrthonormalFrameExtension
import Desingularization.SemistableReduction.InitialFrames.TateDivision
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem frameExtension_of_kernelIdempotentRelation {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hW : ExistsOrthonormalFlag k p) (hI : KernelIdempotentRelation.{u} p) (hT : Desingularization.SemistableReduction.AlgClosedValuedFields.TateDivisionWithBounds.{u}) (hEt : ExistsEtalePresentation.{u} p) (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) :
    FrameExtension k p :=
  FrameExtension.frameExtension_of_tateDivisionWithBounds hW hI hT hEt hMonomialsIndep

theorem existsOrthonormalFrameExtending_of_frameExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : AllOrthonormal k p) (hW : ExistsOrthonormalFlag k p) (h4 : ReductionFiniteOfLarge k p) (hA : TateDecompositionOfFlag k p) (hF : FrameExtension k p)
    (hR : RestrictionIsometric k p) : ExistsOrthonormalFrameExtending k p :=
  FrameExtension.existsOrthonormalFrameExtending hO hW h4 hA hF hR

end Desingularization.SemistableReduction.AffinoidFrames
