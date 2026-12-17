import Foliation.AllRanks.Global.ListedStructures.GluingFromResolutionStatements
import Foliation.AllRanks.Global.ListedStructures.OffBBookkeepingOpenness

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem secondStagePiecesListedForKummer_of_preGood (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hPG : ListedPieceIsPreGood K F X π) :
    SecondStagePiecesListedForKummer K F X π :=
  secondStagePiecesListed_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π) hPG (resolutionInterpolation_kummerResolutionRel_of_resolutionAlongIdealIsPiece K F X π hL4)
    (fun hS ff V La aa Y La' hLP hI hC hRC hE =>
      ((hL4 hS ff V La aa hLP hI hC).2 Y La' hRC).2.2.2.2.2.2.1 hE)

theorem upperPreimageIsBlowupForKummer_of_preGood (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hPG : ListedPieceIsPreGood K F X π) :
    UpperPreimageIsBlowupForKummer K F X π :=
  upperPreimageIsBlowup_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π) (secondStagePiecesListedForKummer_of_preGood K F X π hL4 hPG)

theorem pushforwardIdealsExistForKummer_of_preGood (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hPG : ListedPieceIsPreGood K F X π) :
    PushforwardIdealsExistForKummer K F X π :=
  pushforwardIdealsExistForKummer_of_secondStagePiecesListedForKummer K F X π FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π) (secondStagePiecesListedForKummer_of_preGood K F X π hL4 hPG)

theorem blowupChoiceExistsForKummer_of_preGood (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hPG : ListedPieceIsPreGood K F X π) :
    BlowupChoiceExistsForKummer K F X π :=
  blowupChoiceExistsForKummer_of_secondStagePiecesListedForKummer_upperPreimageIsBlowupForKummer K F X π FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π)
    (secondStagePiecesListedForKummer_of_preGood K F X π hL4 hPG) (upperPreimageIsBlowupForKummer_of_preGood K F X π hL4 hPG)

theorem tauDataAdmissibleForKummer_of_preGood (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hPG : ListedPieceIsPreGood K F X π) :
    TauDataAdmissibleForKummer K F X π :=
  tauDataAdmissibleForKummer_of_secondStagePiecesListedForKummer K F X π FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π) (secondStagePiecesListedForKummer_of_preGood K F X π hL4 hPG)

theorem tauBlowupMiddleForKummer : TauBlowupAgreesBelowEight K F X π (kummerResolutionRel K F X π) :=
  tauBlowupMiddle_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π)

theorem tauBlowupCompatibleForKummer_of_preGood (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hPG : ListedPieceIsPreGood K F X π) :
    TauBlowupCompatibleForKummer K F X π :=
  tauBlowupCompatible_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π) (secondStagePiecesListedForKummer_of_preGood K F X π hL4 hPG)

theorem listedStructuresGlue_of_resolutionStatements_offBOpen [CharZero k] (hLO : ListedEffectiveListIsOn K F X π)
    (hGl : ListedPiecesGlueRelative K F X π) (hGc : AdmissibleGluingExponentsExist.{u})
    (hL3 : FieldCriterion.ResolutionForLists K F X π) (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn)
    (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hL5 : FieldCriterion.ListedStructureSeesIdeals K F X π) (hPG : ListedPieceIsPreGood K F X π)
    (hL13 : FinalStagePiecesListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)) : ListedStructuresGlue K F X π :=
  listedStructuresGlue_of_resolutionStatements K F X π hLO hGl hGc hL3 hRES hL4 hL5 (offBOpenness K F X π) hPG hL13

end Foliation.AllRanks.Global.ListedStructures
