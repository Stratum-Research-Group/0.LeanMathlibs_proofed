import Foliation.AllRanks.Global.Stages.NextChartFractionsFromEtaleCharts
import Foliation.AllRanks.Global.Stages.NormalizationFiniteType
import Foliation.AllRanks.Global.Stages.StageStepComplete

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem nextChartFractionsOfIntegralClosure (Good : CoverGoodness k E) : NextChartFractionsOfIntegralClosure Good := nextChartFractionsOfIntegralClosure_of_stageChartsAreEtaleCharts Good (stageChartsAreEtaleCharts Good)

theorem nextLocalRingsFromIntegralClosure_holds (Good : CoverGoodness k E) : NextLocalRingsFromIntegralClosure Good := nextLocalRingsFromIntegralClosure_of_nextChartFractionsOfIntegralClosure Good (nextChartFractionsOfIntegralClosure Good)

theorem nextPrimesOverPointPaired_holds_of_existsFibrePrimeOverCentres (Good : CoverGoodness k E) (hDZ : ExistsFibrePrimeOverCentres.{u}) : NextPrimesOverPointPaired Good :=
  nextPrimesOverPointPaired_of_existsFibrePrimeOverCentres_of_nextLocalRingsFromIntegralClosure Good hDZ (nextLocalRingsFromIntegralClosure_holds Good)

theorem stageStepExists_of_coverGlueCoarseModel (Good : CoverGoodness k E) (hCov : ExistsChartInputCover.{u}) (hJs : ChartIdealFamiliesExist Good) (hG : ChartIdealsGlue Good)
    (hC : CoarseIdealExists Good) (hM : NormalizedBlowupOpenInModel.{u}) (hB : NextSystemConstructible Good) (hR : RootChartsAreEtaleCharts Good)
    (hB1 : NextChartPrimesLieOver Good) (hCZ : NextChartsEtaleOffZ Good) (hDZ : ExistsFibrePrimeOverCentres.{u}) :
    StageStepExists Good :=
  stageStepExists_of_chartStatements Good hCov hJs hG hC hM hB hR hB1 hCZ hDZ (nextChartFractionsOfIntegralClosure Good)

end Foliation.AllRanks.Global.Stages

end
