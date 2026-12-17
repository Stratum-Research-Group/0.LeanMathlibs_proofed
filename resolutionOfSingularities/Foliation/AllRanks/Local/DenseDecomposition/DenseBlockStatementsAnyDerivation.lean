import Foliation.Curves.Local.NormalModule.ChartFrameDecomposition
import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleStatements
import Foliation.Statement.CodimOneInputsLocalStep
namespace Foliation.AllRanks.Local.DenseDecomposition end Foliation.AllRanks.Local.DenseDecomposition

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Foliation.AllRanks.Local.DenseDecomposition.standingDFree_of_isStandard {K : IntermediateField k Ω} {F : MonomialFrame K} (S : DenseBlockData F) (hS : S.IsStandard) :
    IsStandardDenseData S :=
  ⟨hS.standard, hS.tower_maxThick, hS.tower_mem_field, hS.denseBlock_mem_field, hS.denseBlock_algebraicIndependent, hS.isAlgebraic_adjoin_denseBlock, hS.flatChart_isChart⟩

def _root_.Foliation.AllRanks.Local.DenseDecomposition.DenseBlockHasInfiniteBreadth (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S → 0 < S.trdeg → S.IsInfiniteBreadthBlock

def _root_.Foliation.AllRanks.Local.DenseDecomposition.FramesOnAdmissibleChart (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S → S.IsInfiniteBreadthBlock →
    ∀ (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense), S.AdmissibleChartFrames C Ca zd c

def _root_.Foliation.AllRanks.Local.DenseDecomposition.DenseBlockDerivationDecomposition (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S → S.IsInfiniteBreadthBlock → ∀ (C : ℝ) (zd : BlockData Ω S.trdeg), S.DerivationDecomposition C zd

def _root_.Foliation.AllRanks.Local.DenseDecomposition.FrameCoefficientNearEvaluation (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S → S.IsInfiniteBreadthBlock →
    ∀ (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense), S.CoeffEvApproximation C Ca zd c

def _root_.Foliation.AllRanks.Local.DenseDecomposition.SharpDerivationApproximation (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  ∀ S : DenseBlockData F, IsStandardDenseData S → S.IsInfiniteBreadthBlock → ∀ (C : ℝ) (zd : BlockData Ω S.trdeg), S.DhatGrowthBounds C zd

def _root_.Foliation.AllRanks.Local.DenseDecomposition.NormalConnectionMatrixFormula {K : IntermediateField k Ω} {F : MonomialFrame K} (S : DenseBlockData F) : Prop :=
  IsStandardDenseData S → S.IsDerivationBounded → ∀ hext : Curves.Local.NormalModule.ExtendsDerivation S.derivation S.extendedDerivation,
    ∀ l, S.normalConnection hext (S.relativeDifferentialDense l) = ∑ q, S.connectionEntry l q • S.relativeDifferentialDense q

def _root_.Foliation.AllRanks.Local.DenseDecomposition.NormalConnectionMatrixFormulaForAllData (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop := ∀ S : DenseBlockData F, DenseDecomposition.NormalConnectionMatrixFormula S

section RankOne

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem _root_.Foliation.AllRanks.Local.DenseDecomposition.admissibleChartFrames_of_framesOnAdmissibleChart (h : DenseDecomposition.FramesOnAdmissibleChart K F) (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.AdmissibleChartFrames C Ca zd c :=
  h S (DenseDecomposition.standingDFree_of_isStandard S hS) hL1 C Ca zd c

theorem _root_.Foliation.AllRanks.Local.DenseDecomposition.derivationDecomposition_of_derivationSplittingNormalModuleDual (h : DenseDecomposition.DenseBlockDerivationDecomposition K F) (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock)
    (C : ℝ) (zd : BlockData Ω S.trdeg) : S.DerivationDecomposition C zd :=
  h S (DenseDecomposition.standingDFree_of_isStandard S hS) hL1 C zd

theorem _root_.Foliation.AllRanks.Local.DenseDecomposition.coeffEvApproximation_of_frameCoefficientNearEvaluation (h : DenseDecomposition.FrameCoefficientNearEvaluation K F) (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock)
    (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.CoeffEvApproximation C Ca zd c :=
  h S (DenseDecomposition.standingDFree_of_isStandard S hS) hL1 C Ca zd c

theorem _root_.Foliation.AllRanks.Local.DenseDecomposition.dhatGrowthBounds_of_sharpDerivationApproximation (h : DenseDecomposition.SharpDerivationApproximation K F) (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock)
    (C : ℝ) (zd : BlockData Ω S.trdeg) : S.DhatGrowthBounds C zd :=
  h S (DenseDecomposition.standingDFree_of_isStandard S hS) hL1 C zd

theorem _root_.Foliation.AllRanks.Local.DenseDecomposition.nablaDzEqMatrix_of_normalConnectionMatrixFormulaForAllData (h : DenseDecomposition.NormalConnectionMatrixFormulaForAllData K F) (S : DenseBlockData F) : S.NablaDzEqMatrix :=
  fun hS hbdd hext l => h S (DenseDecomposition.standingDFree_of_isStandard S hS) hbdd hext l

end RankOne

end Foliation.AllRanks.Local.GoodLocus
