import Foliation.AllRanks.Global.Assembly.ChartGaloisGroup
import Foliation.AllRanks.Global.Assembly.KummerChartTangentReadings

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem kummerPieceIsAbelianQuotient : KummerPieceIsAbelianQuotient.{u} := by
  intro k E _ _ _ _ _ _ K L hK hKL hKum hab F B _hBfg hBL hfrac hB
  letI := chartGaloisGroupAction K B hB
  refine ⟨chartGaloisGroup K B hB, chartGaloisGroupCommGroup K L hab B hBL hB, finite_chartGaloisGroup K L hKum B hBL hB, chartGaloisGroupAction K B hB,
    chartGaloisGroup_smulCommClass K B hB, restrictToInvariants K B hB, restrictToInvariants_bijective K hK B hB, fun a => rfl, fun g => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_of_mem_chartGaloisGroup K B hB g
    exact ⟨σ, fun b => hσ b⟩
  · letI := specFunctionFieldAlgebra B
    letI := specFunctionFieldKAlgebra k B
    refine ⟨baseFieldToChartFunctionField K L hKL B hBL hfrac, fun a => ?_, fun r x => logFoliationOnChart_eq_logFoliationOn K L hK hKL hKum F B hBL hfrac x⟩
    rw [baseFieldToChartFunctionField_apply]
    have : IntermediateField.inclusion hKL (a : K) = subalgebraToIntermediateField L B hBL ((restrictToInvariants K B hB a : FixedPoints.subring B _) : B) :=
      Subtype.ext rfl
    rw [this, fieldEquivFunctionFieldSpec_subalgebraToIntermediateField]

end Foliation.AllRanks.Global.Assembly
