import Foliation.AllRanks.Global.Assembly.GaloisQuotientChart
import Foliation.AllRanks.Global.Assembly.StrengthenedChartStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem kummerPieceIsFaithfulAbelianQuotient : KummerPieceIsFaithfulAbelianQuotient.{u} := by
  intro k E _ _ _ _ _ _ K L hK hKL hKum hab F B _hBfg hBL hfrac hB
  letI := chartGaloisGroupAction K B hB
  refine ⟨chartGaloisGroup K B hB, chartGaloisGroupCommGroup K L hab B hBL hB, finite_chartGaloisGroup K L hKum B hBL hB, chartGaloisGroupAction K B hB,
    chartGaloisGroup_smulCommClass K B hB, restrictToInvariants K B hB, restrictToInvariants_bijective K hK B hB, restrictToInvariants_coe K B hB, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
    exact ⟨σ, hσ⟩
  · intro g hg
    exact Subtype.ext (AlgEquiv.ext fun b => hg b)
  · letI := specFunctionFieldAlgebra B
    letI := specFunctionFieldKAlgebra k B
    refine ⟨baseFieldToChartFunctionField K L hKL B hBL hfrac, fun a => ?_,
      fun _ x => logFoliationOnChart_eq_logFoliationOn K L hK hKL hKum F B hBL hfrac x⟩
    rw [baseFieldToChartFunctionField_apply, ← fieldEquivFunctionFieldSpec_subalgebraToIntermediateField]
    exact congrArg (fieldEquivFunctionFieldSpec L B hBL hfrac) (Subtype.ext rfl)

end Foliation.AllRanks.Global.Assembly
