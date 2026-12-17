import Foliation.AllRanks.Local.Assembly.ChoicesOfFramesExist
import Foliation.AllRanks.Local.LieAlgebroid.LieAlgebroidFrame
import Foliation.AllRanks.Local.LieAlgebroid.DerivationOrder
import Foliation.AllRanks.Local.Splitting.UnconditionalSplittingStatements

universe u

namespace Foliation.AllRanks.Local.Assembly

open Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting LieAlgebroid

theorem localUniformization_all_of_inputs (hL1 : TangentModuleGradedFree.{u}) (hBr : ExistsMatrixModelOfResidueAlgebroid.{u}) (hP0 : ExistsUnitChartOfImageNotContinuous.{u}) (hL4 : ResidueConnectionsFlat.{u})
    (hL5 : ResidueDataSymmetries.{u})
    (hI : ∀ (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
      (K : IntermediateField k Ω) (F : MonomialFrame K), ExistsDegreeZeroPhiLtTau K F)
    (hII : ExistsUnitChartOfPhiLtTau.{u})
    (hT : ∀ (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E],
      TerminalCase.Statement.TerminalCaseConclusion (k := k) (Ω := Ω) (E := E))
    (hS : ∀ (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω],
      SlicingLemma k Ω)
    (hAmb : RationalChartsAmbientChange.{u}) : Statement.RationalChartsExistAllDims.{u} :=
  localUniformization_of_dichotomy (frameAndHomogeneousBasesExist_of_gradedFreeTangentModule hL1) hBr (fun _k _Ω _ _ _ _ K F => exists_turrittinDecomp K F)
    (localUniformization_nonterminal_of_inputs hP0 hL4 lieAlgebroidFrameDecomposition derivationOrder_and_boundaryBracket hL5 hI hII) hT hS hAmb

end Foliation.AllRanks.Local.Assembly
