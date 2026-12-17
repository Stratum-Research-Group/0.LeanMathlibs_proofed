import Foliation.AllRanks.Global.Stages.StageExamples
import Foliation.AllRanks.Global.Stages.InvariantMaximum
import Foliation.AllRanks.Global.Stages.ChainFromSteps

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem finishedStageChainExists_of_initialStageSystemExists_stageStepExists (Good : CoverGoodness k E) (h0 : InitialStageSystemExists Good) (hstep : StageStepExists Good) :
    FinishedStageChainExists Good :=
  finishedStageChainExists_of_initialStageSystemExists_stageStepExists_maxValueExists Good h0 hstep (maxValueExists_holds Good) Resolution.AnyUniverse.invariantValuesWellOrdered

theorem rootStackResolutionInCharts_of_chart_inputs (Good : CoverGoodness k E) (hPres : PresentationSystemExists Good) (h0 : InitialStageSystemExists Good)
    (hstep : StageStepExists Good) (hEnd : FinishedGivesGoodCover Good) (hP6 : StageChainResolutionProperties Good) (hP7 : StageChainArbitraryEtaleCharts Good) :
    RootStackResolutionInCharts k E Good :=
  resolutionFromStageSteps_holds Good hPres (finishedStageChainExists_of_initialStageSystemExists_stageStepExists Good h0 hstep) hEnd hP6 hP7

end Foliation.AllRanks.Global.Stages
