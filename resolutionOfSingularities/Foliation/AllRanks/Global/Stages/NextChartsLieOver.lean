import Foliation.AllRanks.Global.Stages.LiesOverOfIntegralClosure
import Foliation.AllRanks.Global.Stages.RootChartNormalFiniteType

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem localIntegralClosureRelationOnStageCharts (Good : CoverGoodness k E) : LocalIntegralClosureRelationOnStageCharts Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc, -⟩ := hctx
  exact hc.2.2.2.2

theorem nextChartPrimesLieOver (Good : CoverGoodness k E) : NextChartPrimesLieOver Good := nextChartPrimesLieOver_of_integralClosureRel Good (localIntegralClosureRelationOnStageCharts Good)

end Foliation.AllRanks.Global.Stages

end
