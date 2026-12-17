import Foliation.AllRanks.Global.Stages.QuotientChartAtClosedPointProof
import Foliation.AllRanks.Global.Stages.QuotientChartFromChartLevel
import Foliation.AllRanks.Global.FieldCriterion.DecompositionRingEtale

universe u

namespace Foliation.AllRanks.Global.Stages

theorem quotientChartAtClosedPoints {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) :
    QuotientChartAtClosedPoints Good :=
  quotientChartAtClosedPoints_of_quotientChartAtClosedPointOfChart Good (QuotientChart.quotientChartAtClosedPointOfChart_of_decompositionRingEtaleLocally FieldCriterion.decompositionRingEtaleLocally)

end Foliation.AllRanks.Global.Stages
