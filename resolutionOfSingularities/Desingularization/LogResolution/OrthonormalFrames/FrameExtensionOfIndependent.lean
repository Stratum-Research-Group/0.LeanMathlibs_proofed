import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalFrameExtension
import Desingularization.LogResolution.OrthonormalFrames.FrameExtendsIndependent
universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem frameExtendsIndependent_of_exists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hW : ExistsOrthonormalFlagBasis k p) (hI : KernelInSqAddPolyRelations.{u} p) (hT : Desingularization.LogResolution.AlgClosedValuedFields.TateSubmoduleNormedGenerators.{u}) (hEt : ExistsEtalePresentation.{u} p) (hMonomialsIndep : PBasisMonomialsIndependent.{u} p) :
    FrameExtendsIndependent k p :=
  ClosedGeneratedSubring.frameExtendsIndependent hW hI hT hEt hMonomialsIndep

theorem orthonormalFrameExtension_of_frameExtendsIndependent {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : ForallOrthonormal k p) (hW : ExistsOrthonormalFlagBasis k p) (h4 : FiniteOverHullOfLarge k p) (hA : TateSpanOfFlagBasis k p) (hF : FrameExtendsIndependent k p)
    (hR : RestrictionIsometricRingHom k p) : OrthonormalFrameExtension k p :=
  ClosedGeneratedSubring.orthonormalFrameExtension hO hW h4 hA hF hR

end Desingularization.LogResolution.DeckTransformations
