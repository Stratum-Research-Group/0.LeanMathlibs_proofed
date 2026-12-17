import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.FiberNormOfDeckPoints
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem normEquivalenceTransferOfBounded : NormEquivalenceTransferOfBounded.{u} := Desingularization.SemistableReduction.AffinoidFrames.FiberNorms.normEquivalenceTransferOfBounded

theorem taylorExpansionPreservesState {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataPointConjugate k p) (hTL : UniversalPolydiscs.TowerProperties.{u} p)
    (hU : UniversalPolydiscs.IsometryExtends.{u}) (hBK : BlockNormByCoefficients k p) (hDP : PointsDifferByDeck k p) : TaylorExpansionPreservesState k p :=
  FiberNorms.taylorExpansionPreservesState_of_sameFiberNorm hConj hBC hLC hTL hU
    (FiberNorms.sameFiberNormOfTowerEvalEq_of_fiberNormEqOfTowerEvalEq hTL (FiberNorms.fiberNormEqOfTowerEvalEq_of_pointsDifferByDeck hBK hDP normEquivalenceTransferOfBounded))

end Desingularization.SemistableReduction.AffinoidFrames
