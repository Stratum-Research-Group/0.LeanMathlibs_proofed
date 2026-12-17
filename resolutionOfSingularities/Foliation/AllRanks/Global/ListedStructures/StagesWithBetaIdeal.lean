import Foliation.AllRanks.Global.ListedStructures.OffBPartsOfFirstStage
import Foliation.AllRanks.Global.ListedStructures.FirstStageExists
import Foliation.AllRanks.Global.ListedStructures.SecondStageExists
import Foliation.AllRanks.Global.ListedStructures.FourthStageExists
import Foliation.AllRanks.Global.ListedStructures.InterpolationIdealInvertibility
import Foliation.AllRanks.Global.FieldCriterion.FrameBetaIsIdeal

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem firstStageExists_of_resolutionAlongIdealIsPiece_listedStructureSeesIdeals (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hL5 : FieldCriterion.ListedStructureSeesIdeals K F X π) : FirstStageExists K F X π :=
  firstStageExists_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece_listedStructureSeesIdeals K F X π FieldCriterion.frameReducedIdealIsIdeal_holds hRES hL4 hL5

theorem secondStageExists_kummerResolutionRel_of_resolutionAlongIdealIsPiece (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hL3b : ListedPieceRestrictOpen K F X π) : SecondStageExists K F X π (kummerResolutionRel K F X π) :=
  secondStageExists_kummerResolutionRel_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece K F X π FieldCriterion.frameReducedIdealIsIdeal_holds hRES hL4 hL3b

theorem finalStageExists_of_tauBlowupCompatible (RC : IdealResolutionRel K F X π) (RL : ListResolutionRel K F X π) (h3 : TauBlowupCompatible K F X π RC) :
    FinalStageExists K F X π RC RL :=
  finalStageExists_of_frameReducedIdealIsIdeal_tauBlowupCompatible K F X π RC RL FieldCriterion.frameReducedIdealIsIdeal_holds h3

theorem offBBookkeeping_of_cutLociAreOpen (hop : CutLociAreOpen K F X π) : OffBBookkeeping K F X π :=
  offBBookkeeping_of_frameReducedIdealIsIdeal_cutLociAreOpen K F X π FieldCriterion.frameReducedIdealIsIdeal_holds hop

theorem resolutionInterpolation_kummerResolutionRel_of_resolutionAlongIdealIsPiece (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) : ResolutionInterpolation K F X π (kummerResolutionRel K F X π) :=
  resolutionInterpolation_kummerResolutionRel_of_frameReducedIdealIsIdeal_resolutionAlongIdealIsPiece K F X π FieldCriterion.frameReducedIdealIsIdeal_holds hL4

end Foliation.AllRanks.Global.ListedStructures
