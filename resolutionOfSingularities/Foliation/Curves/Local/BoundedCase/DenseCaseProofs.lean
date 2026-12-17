import Foliation.Curves.Local.BoundedCase.CasePhiEqBound
import Foliation.Curves.Local.BoundedCase.CaseSLtPhi
import Foliation.Curves.Local.BoundedCase.CaseSEqPhi
import Foliation.Curves.Local.BoundedCase.CasePhiLtS
import Foliation.Curves.Local.BoundedCase.AssemblyOfCases
import Foliation.Curves.Local.BoundedCase.InputStatementProofs
import Foliation.Curves.Local.NormalModule.InfiniteBreadthBlockStatementsHold
import Foliation.Curves.Local.NormalModule.ResidueConnectionMatrixHolds
import Foliation.Curves.Local.NormalModule.CyclicVectorOverCompletion
import Foliation.Curves.Local.NormalModule.ConnectionMatrixOnDz
import Foliation.Curves.Local.ThickTowers.AdaptedChart

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem denseCaseExists_of_inputs (I : DenseCaseInputs K F) (J : LocalConstructionInputs K F) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) :
    DenseCaseExists K F D :=
  denseCaseExists_of_four_cases I J
    (fun _ I U hU h1 h2 h3 => BoundedCaseChoices.denseCase_phiEqBound I U hU h1 h2 h3)
    (fun _ I U hU h1 h2 => BoundedCaseChoices.denseCase_sLtPhi I U hU h1 h2)
    (fun _ I U hU h1 h2 h3 => BoundedCaseChoices.denseCase_sEqPhi I U hU h1 h2 h3)
    (fun _ I U hU h1 h2 h3 h4 => BoundedCaseChoices.denseCase_phiLtS I U hU h1 h2 h3 h4) D

variable (K F) in

theorem denseCaseInputs_holds (hstd : IsStandardFramedSetup K F) : DenseCaseInputs K F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, h1, -, -, -, -, -, -, h7, hmon, -, -, -, h9, h10, h11, h12, -,
    -, h15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hstd
  exact ⟨hstd, hD1, hB, h1, h7, h9, h10, h11, h12, h15, hmon, phiBaseFieldEqInfFrameCoeffs K F, ThickTowers.adaptedChart_exists K F,
    ThickTowers.exists_chart_scaled_derivation_mem_lattice K F, continuousExtensionOfBounded K F,
    fun S hS hc2 C Ca zd c => S.admissibleChartFrames_of_isStandard hS (S.isInfiniteBreadthBlock hS hc2) C Ca zd c,
    fun S hS hc2 C zd => S.derivationDecomposition_of_isStandard hS (S.isInfiniteBreadthBlock hS hc2) C zd,
    fun S hS hc2 C zd => S.dhatGrowthBounds_of_isStandard hS (S.isInfiniteBreadthBlock hS hc2) C zd,
    fun S hS hc2 C Ca zd c => S.approxConnectionMatrixBounds_of_isStandard hS (S.isInfiniteBreadthBlock hS hc2) C Ca zd c,
    fun S hS hc2 C M s0 zd c => S.zetaDerivativeLinearForm_of_isStandard hS (S.isInfiniteBreadthBlock hS hc2) C M s0 zd c,
    fun S => S.residueConnectionBound, evalLiesInTopField K F⟩

variable (K F) in

theorem localConstructionInputs_holds (hstd : IsStandardFramedSetup K F) : LocalConstructionInputs K F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, hL2c, -, -, -, -, -, -, -, -, -, -, -, h10, -, -, -,
    -, h15, -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hstd
  exact ⟨maxThickChartExists K F, fun S hS hc2 => S.isInfiniteBreadthBlock hS hc2,
    fun S => S.exists_cyclic_vector_companion hL2c h15 hB h10 hD1, fun S => S.normalConnection_relativeDifferentialDense_eq_sum_B h15 hB h10,
    fun S => S.existsBasisNearCompanion, fun S => S.blockAndBoundAfterBasisChange, fun S hS hc2 C Ca => S.admissibleChartsExist hS hc2 C Ca⟩

variable (K F) in

theorem denseCaseExists (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : DenseCaseExists K F D := fun hstd =>
  denseCaseExists_of_inputs (denseCaseInputs_holds K F hstd) (localConstructionInputs_holds K F hstd) D hstd

end Foliation.Curves.Local.BoundedCase
