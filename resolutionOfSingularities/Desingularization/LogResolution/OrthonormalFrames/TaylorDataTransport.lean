import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.BlockNormConstantOnFibers
universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem supNormEquivTransferOfBounded : SupNormEquivTransferOfBounded.{u} := Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers.supNormEquivTransferOfBounded

theorem taylorDataTransportsState {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataConjugate k p) (hTL : FiberSystems.TowerProperties.{u} p)
    (hU : FiberSystems.IsometryExtends.{u}) (hBK : BlockNormEqCoeffNorm k p) (hDP : SameFiberPointsDifferByDeckTransformation k p) : TaylorDataTransportsState k p :=
  BlockNormsOnFibers.taylorDataTransportsState_of_sameBlockOnFibers hConj hBC hLC hTL hU
    (BlockNormsOnFibers.sameBlockOnFibers_of_blockNormConstantOnFibers hTL (BlockNormsOnFibers.blockNormConstantOnFibers_of_blockNormEqCoeffNorm hBK hDP supNormEquivTransferOfBounded))

end Desingularization.LogResolution.DeckTransformations
