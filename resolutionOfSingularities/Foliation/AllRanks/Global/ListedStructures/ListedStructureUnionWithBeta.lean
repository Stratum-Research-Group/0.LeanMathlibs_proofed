import Foliation.AllRanks.Global.ListedStructures.LocalRingCoincidences
import Foliation.AllRanks.Global.ListedStructures.ResolutionForListsStage

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listedStructuresGlue_of_stages_kummerResolutionRel_of_frameReducedIdealIsIdeal [CharZero k] (hβ : FrameReducedIdealIsIdeal.{u}) (hLO : ListedEffectiveListIsOn K F X π)
    (hGl : ListedPiecesGlueRelative K F X π) (hGc : AdmissibleGluingExponentsExist.{u})
    (hL3 : FieldCriterion.ResolutionForLists K F X π) (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn)
    (hD5 : FirstStageExists K F X π) (hL9 : OffBBookkeeping K F X π) (hD6 : SecondStageExists K F X π (kummerResolutionRel K F X π))
    (hL11 : SecondStagePiecesListed K F X π (kummerResolutionRel K F X π)) (hCh : BlowupChoiceExists K F X π (kummerResolutionRel K F X π))
    (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) (hA3 : FinalStageExists K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π))
    (hL13 : FinalStagePiecesListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)) : ListedStructuresGlue K F X π :=
  listedStructuresGlue_of_stages K F X π _ _ hβ hLO hGl hGc hD5 hL9 hD6 hL11 hCh (listResolutionExists_kummerResolutionRel_kummerListResolutionRel_of_resolutionForLists K F X π hL3 hRES hL4) hA3 hL13
    (stagesCoincideOnSlabs_of_secondStagePiecesListed_finalStagePiecesListed K F X π _ _ hβ hL9 hL11 hL13)

end Foliation.AllRanks.Global.ListedStructures
