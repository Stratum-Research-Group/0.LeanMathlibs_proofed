import Foliation.AllRanks.Global.Stages.CoarseIdealFromGluingAndPieces
import Foliation.AllRanks.Global.Stages.IdealGluingBasicOpens
import Foliation.AllRanks.Global.Stages.ChartPieceCoverProof

namespace Foliation.AllRanks.Global.Stages

universe u

theorem coarseIdealDataExists {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) :
    CoarseIdealDataExists Good :=
  coarseIdealDataExists_of_inputs Good idealGluing (stableFieldContainingChartsExists Good) (chartIdealsAgreeOnValuationRings Good) (ChartLocalization.basicOpenPiecesCoverIntegralClosure Good) (chartIdealFinitelyGenerated Good)

theorem coarseIdealAtConstructedCharts {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) :
    CoarseIdealAtConstructedCharts Good :=
  coarseIdealAtConstructedCharts_of_idealGluing_of_basicOpenPieces Good idealGluing (ChartLocalization.basicOpenPiecesCoverIntegralClosure Good)

end Foliation.AllRanks.Global.Stages
