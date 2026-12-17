import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockStatementsAnyDerivation
namespace Foliation.AllRanks.Local.DenseDecomposition end Foliation.AllRanks.Local.DenseDecomposition

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def _root_.Foliation.AllRanks.Local.DenseDecomposition.NormalMatrixApproximation (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S → S.IsInfiniteBreadthBlock →
    ∀ (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense), S.ApproxConnectionMatrixBounds C Ca zd c

theorem _root_.Foliation.AllRanks.Local.DenseDecomposition.approxConnectionMatrixBounds_of_normalMatrixApproximation {K : IntermediateField k Ω} {F : MonomialFrame K} (h : DenseDecomposition.NormalMatrixApproximation K F)
    (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.ApproxConnectionMatrixBounds C Ca zd c :=
  h S (DenseDecomposition.standingDFree_of_isStandard S hS) hL1 C Ca zd c

end Foliation.AllRanks.Local.GoodLocus
