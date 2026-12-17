import Foliation.Curves.Local.NormalModule.EvaluationAndGrowthBounds
import Foliation.Curves.Local.NormalModule.ZetaDerivativeLinearization
import Foliation.Curves.Local.NormalModule.ConnectionMatrixApproximation
import Foliation.Curves.Local.NormalModule.UnboundedCase
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.Curves.Local.NormalModule

open Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : Foliation.Curves.Local.NormalModule.DenseBlockData F)

theorem admissibleChartFrames_of_isStandard (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) :
    S.AdmissibleChartFrames C Ca zd c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmon, -, -, -, -, hL10, -, -,
    hLAT, hL14, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  exact S.admissibleChartFrames_of_interface hS hL1 hL10 hL14 hL15 hB hLAT hmon C Ca zd c

theorem derivationDecomposition_of_isStandard (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C : ℝ) (zd : BlockData Ω S.trdeg) : S.DerivationDecomposition C zd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, -, -, -, -, -, -, -, -, -, hOC, -, -, hL10, -, -,
    -, -, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  exact S.derivation_decomposition_of_zData hS hL1 hL10 hL15 hB hOC hD1 C zd

theorem coeffEvApproximation_of_isStandard (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) :
    S.CoeffEvApproximation C Ca zd c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, hL10, hTAY, -,
    -, -, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  exact S.f_sub_denseEval_f_mem_and_nu_ge hS hL1 hTAY hEV hL7 hB hmon hL10 hL15 C Ca zd c

theorem dhatGrowthBounds_of_isStandard (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C : ℝ) (zd : BlockData Ω S.trdeg) : S.DhatGrowthBounds C zd := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, hL10, hTAY, -,
    hLAT, hL14, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  exact S.phi_extendedDerivation_lower_bounds hS hL1 hTAY hEV hL7 hB hmon hL10 hL14 hL15 hLAT C zd

theorem approxConnectionMatrixBounds_of_isStandard (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) :
    S.ApproxConnectionMatrixBounds C Ca zd c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, hL10, hTAY, -,
    hLAT, hL14, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  exact S.approxConnectionMatrixBounds_of_interface hS hL1 hTAY hEV hL7 hB hLAT hmon hL14 hL15 C Ca zd c
    (S.admissibleChartFrames_of_interface hS hL1 hL10 hL14 hL15 hB hLAT hmon C Ca zd c)

theorem zetaDerivativeLinearForm_of_isStandard (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C M s0 : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) :
    S.ZetaDerivativeLinearForm C M s0 zd c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, hmon, -, -, -, hEV, hL10, hTAY, -,
    hLAT, hL14, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  exact S.zetaDerivativeLinearForm hS hL1 hTAY hEV hL7 hB hLAT hmon C M s0 zd c
    (fun Ca => (Foliation.Curves.Local.NormalModule.DenseBlockData.admissibleChartFrames_of_isStandard S) hS hL1 C Ca zd c) ((Foliation.Curves.Local.NormalModule.DenseBlockData.derivationDecomposition_of_isStandard S) hS hL1 C zd)
    (fun Ca => (Foliation.Curves.Local.NormalModule.DenseBlockData.approxConnectionMatrixBounds_of_isStandard S) hS hL1 C Ca zd c)

theorem unboundedCaseGoodChartExists_of_isStandard (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (C : ℝ) : S.UnboundedCaseGoodChartExists C := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, hL1c, -, -, hL4p, hLF1, hLF2, -, hL7, hmon, -, hOC, -, hEV,
    hL10, hTAY, -, hLAT, -, hL15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hS.standard
  exact S.exists_defect_exponent_of_unbounded hS hL1 hTAY hEV hL7 hB hLAT hmon hL10 hL15 hL4p hLF1 hLF2 hOC hD1 hL1c C
    (fun zd c => (Foliation.Curves.Local.NormalModule.DenseBlockData.admissibleChartFrames_of_isStandard S) hS hL1 C 0 zd c) (fun zd => (Foliation.Curves.Local.NormalModule.DenseBlockData.derivationDecomposition_of_isStandard S) hS hL1 C zd)
    (fun zd => (Foliation.Curves.Local.NormalModule.DenseBlockData.dhatGrowthBounds_of_isStandard S) hS hL1 C zd) (fun zd c => (Foliation.Curves.Local.NormalModule.DenseBlockData.approxConnectionMatrixBounds_of_isStandard S) hS hL1 C 0 zd c)

end DenseBlockData

end Foliation.Curves.Local.NormalModule

namespace Foliation.Curves.Local.NormalModule.DenseBlockData
end Foliation.Curves.Local.NormalModule.DenseBlockData
