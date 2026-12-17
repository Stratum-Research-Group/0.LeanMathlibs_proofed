import Foliation.AllRanks.Global.FieldCriterion.EtaleDescentOfFreeness
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverGoodProof
import Foliation.AllRanks.Global.Stages.NormalizationEtaleBaseChange

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification LocalGoodness InvariantIdeals Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerChartGoodOfHenselianCover_of_divisorialSpanDescends {K : IntermediateField k E} {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} (hD2 : DivisorialSpanConditionDescends K F X π) : KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_of_normalisationCommutesEtaleBaseChange_of_divisorialSpanDescends (Stages.EtaleBaseChange.normEtBCSt (k := k) (E := E)) finerCoverGood hD2

end Foliation.AllRanks.Global.FieldCriterion
