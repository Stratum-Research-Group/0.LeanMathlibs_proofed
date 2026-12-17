import Foliation.AllRanks.Global.Stages.StepIdealAssembly
import Foliation.AllRanks.Global.Stages.NextPrimesOverPoint
import Foliation.AllRanks.Global.Stages.NormalizationFiniteTypeProof
import Foliation.AllRanks.Global.Stages.NextPairStep
import Foliation.AllRanks.Global.Stages.NextChartFractionsReduction

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem stageStepExists_of_chartStatements (Good : CoverGoodness k E) (hCov : ExistsChartInputCover.{u}) (hJs : ChartIdealFamiliesExist Good) (hG : ChartIdealsGlue Good)
    (hC : CoarseIdealExists Good) (hM : NormalizedBlowupOpenInModel.{u}) (hB : NextSystemConstructible Good) (hR : RootChartsAreEtaleCharts Good)
    (hB1 : NextChartPrimesLieOver Good) (hCZ : NextChartsEtaleOffZ Good) (hDZ : ExistsFibrePrimeOverCentres.{u}) (hZc : NextChartFractionsOfIntegralClosure Good) :
    StageStepExists Good :=
  stageStepExists_of_inputs Good hCov hJs hG hC hM hB hR hB1 hCZ (nextPrimesOverPointPaired_of_existsFibrePrimeOverCentres_of_nextLocalRingsFromIntegralClosure Good hDZ (nextLocalRingsFromIntegralClosure_of_nextChartFractionsOfIntegralClosure Good hZc))
    (nextFibreProductEtale_of_rootChartsAreEtaleCharts Good hR) (nextLocalRingsFromIntegralClosure_of_nextChartFractionsOfIntegralClosure Good hZc)

end Foliation.AllRanks.Global.Stages

end
