import Foliation.AllRanks.Local.GradedData.GradedLogDerivationExpansion
import Foliation.AllRanks.Local.GradedData.ChartExpansionInstances

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem unitChart_of_notTangent_overGivenChart : GradedData.GoodScalingNonzeroConstantTerm (k := k) (Ω := Ω) (E := E) :=
  GradedData.gradedLogDerivationExpansion_of_generalExponents GradedData.chartExpansionGeneralExponents

end Foliation.AllRanks.Local.LieAlgebroid
