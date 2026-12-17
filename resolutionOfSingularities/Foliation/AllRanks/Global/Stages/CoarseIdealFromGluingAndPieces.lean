import Foliation.AllRanks.Global.Stages.CoarseIdealFromData
import Foliation.AllRanks.Global.Stages.CoarseIdealFieldAndGenerators
import Foliation.AllRanks.Global.Stages.CoarseIdealValuativeAgreement

namespace Foliation.AllRanks.Global.Stages

universe u

theorem coarseIdealAtConstructedCharts_of_idealGluing_of_basicOpenPieces {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hGl : IdealGluing.{u}) (hPc : BasicOpenPiecesCoverIntegralClosure Good) : CoarseIdealAtConstructedCharts Good :=
  coarseIdealAtConstructedCharts_of_coarseIdealDataExists Good (coarseIdealDataExists_of_inputs Good hGl (stableFieldContainingChartsExists Good) (chartIdealsAgreeOnValuationRings Good) hPc (chartIdealFinitelyGenerated Good))

end Foliation.AllRanks.Global.Stages
