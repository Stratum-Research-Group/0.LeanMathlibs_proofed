import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockDerivativeExpansion
import Foliation.AllRanks.Local.DenseDecomposition.NormalConnectionAnyDerivation
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockTranscendence
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.DenseDecomposition

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.NormalModule Foliation.Statement Foliation.AllRanks.Local.DenseDecomposition

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem denseBlockHasInfiniteBreadth (K : IntermediateField k Ω) (F : MonomialFrame K) : DenseBlockHasInfiniteBreadth K F :=
  fun S hS hc2 => isInfiniteBreadthBlock_of_dfree S hS hc2

theorem framesOnAdmissibleChart (K : IntermediateField k Ω) (F : MonomialFrame K) : FramesOnAdmissibleChart K F := by
  intro S hS hL1 C Ca zd c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmon, -, -, -, -, hL10, -, -,
    hLAT, hL14, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.std
  exact admissibleChartFrames_of_dfree S hS hL1 hL10 hL14 hL15 hB hLAT hmon C Ca zd c

theorem denseBlockDerivationDecomposition (K : IntermediateField k Ω) (F : MonomialFrame K) : DenseBlockDerivationDecomposition K F := by
  intro S hS hL1 C zd
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, -, -, -, -, -, -, -, -, -, hOC, -, -, hL10, -, -,
    -, -, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.std
  exact derivationDecomposition_of_dfree S hS hL1 hL10 hL15 hB hOC hD1 C zd

theorem frameCoefficientNearEvaluation (K : IntermediateField k Ω) (F : MonomialFrame K) : FrameCoefficientNearEvaluation K F := by
  intro S hS hL1 C Ca zd c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, hL10, hTAY, -,
    -, -, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.std
  exact coeffEvApproximation_of_dfree S hS hL1 hTAY hEV hL7 hB hmon hL10 hL15 C Ca zd c

theorem sharpDerivationApproximation (K : IntermediateField k Ω) (F : MonomialFrame K) : SharpDerivationApproximation K F := by
  intro S hS hL1 C zd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, hL10, hTAY, -,
    hLAT, hL14, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.std
  exact dhatGrowthBounds_of_dfree S hS hL1 hTAY hEV hL7 hB hmon hL10 hL14 hL15 hLAT C zd

theorem normalMatrixApproximation (K : IntermediateField k Ω) (F : MonomialFrame K) : NormalMatrixApproximation K F := by
  intro S hS hL1 C Ca zd c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, hL10, hTAY, -,
    hLAT, hL14, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.std
  exact approxConnectionMatrixBounds_of_dfree S hS hL1 hTAY hEV hL7 hB hLAT hmon hL14 hL15 C Ca zd c
    (Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart K F S hS hL1 C Ca zd c)

theorem denseCoordinateDerivativeExpansionForAllData (K : IntermediateField k Ω) (F : MonomialFrame K) : Foliation.AllRanks.Local.DenseDecomposition.DenseCoordinateDerivativeExpansionForAllData K F := by
  intro S hS hL1 C N zd c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, -, hTAY, -,
    hLAT, -, -, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.std
  exact c3P5gen_of_interface S hS hL1 hTAY hEV hL7 hB hLAT hmon C N zd c
    (fun Ca => Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart K F S hS hL1 C Ca zd c) (Foliation.AllRanks.Local.DenseDecomposition.denseBlockDerivationDecomposition K F S hS hL1 C zd)
    (fun Ca => Foliation.AllRanks.Local.DenseDecomposition.normalMatrixApproximation K F S hS hL1 C Ca zd c)

theorem normalConnectionMatrixFormulaForAllData (K : IntermediateField k Ω) (F : MonomialFrame K) : NormalConnectionMatrixFormulaForAllData K F := by
  intro S hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL10, -, -,
    -, -, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.std
  exact normalConnectionMatrixFormula_of_interface S hL15 hB hL10 hS

section RankOne

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem zetaDerivativeLinearForm_of_isStandard (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C M s0 : ℝ)
    (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.ZetaDerivativeLinearForm C M s0 zd c :=
  Foliation.AllRanks.Local.DenseDecomposition.zetaDerivativeLinearForm_of_denseCoordinateDerivativeExpansion S hS hL1 C M s0 zd c
    (Foliation.AllRanks.Local.DenseDecomposition.denseCoordinateDerivativeExpansionForAllData K F S (standingDFree_of_isStandard S hS) hL1 C _ zd c)
    (fun Ca => admissibleChartFrames_of_framesOnAdmissibleChart (Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart K F) S hS hL1 C Ca zd c)

theorem approxConnectionMatrixBounds_of_isStandard (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C Ca : ℝ)
    (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : S.ApproxConnectionMatrixBounds C Ca zd c :=
  approxConnectionMatrixBounds_of_normalMatrixApproximation (Foliation.AllRanks.Local.DenseDecomposition.normalMatrixApproximation K F) S hS hL1 C Ca zd c

theorem nablaDzEqMatrix (S : DenseBlockData F) : S.NablaDzEqMatrix :=
  nablaDzEqMatrix_of_normalConnectionMatrixFormulaForAllData (Foliation.AllRanks.Local.DenseDecomposition.normalConnectionMatrixFormulaForAllData K F) S

end RankOne

end Foliation.AllRanks.Local.DenseDecomposition
