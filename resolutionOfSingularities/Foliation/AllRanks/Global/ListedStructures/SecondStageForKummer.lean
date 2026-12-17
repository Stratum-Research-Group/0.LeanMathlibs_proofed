import Foliation.AllRanks.Global.ListedStructures.SecondStageProjective
import Foliation.AllRanks.Global.ListedStructures.StagesWithBetaIdeal

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem secondStagePiecesListedForKummer_of_offBOpen (hop : CutLociAreOpen K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) : SecondStagePiecesListedForKummer K F X π :=
  secondStagePiecesListed_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping_of_cutLociAreOpen K F X π hop) hPG
    (resolutionInterpolation_kummerResolutionRel_of_resolutionAlongIdealIsPiece K F X π hL4)
    (fun hS ff V La aa Y La' hLP hI hC hRC hE =>
      ((hL4 hS ff V La aa hLP hI hC).2 Y La' hRC).2.2.2.2.2.2.1 hE)

theorem upperPreimageIsBlowupForKummer_of_offBOpen (hop : CutLociAreOpen K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) : UpperPreimageIsBlowupForKummer K F X π :=
  upperPreimageIsBlowup_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping_of_cutLociAreOpen K F X π hop)
    (secondStagePiecesListedForKummer_of_offBOpen K F X π hop hL4 hPG)

theorem pushforwardIdealsExistForKummer_of_offBOpen (hop : CutLociAreOpen K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) : PushforwardIdealsExistForKummer K F X π :=
  pushforwardIdealsExistForKummer_of_secondStagePiecesListedForKummer K F X π FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping_of_cutLociAreOpen K F X π hop)
    (secondStagePiecesListedForKummer_of_offBOpen K F X π hop hL4 hPG)

theorem blowupChoiceExistsForKummer_of_offBOpen (hop : CutLociAreOpen K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) : BlowupChoiceExistsForKummer K F X π :=
  blowupChoiceExistsForKummer_of_secondStagePiecesListedForKummer_upperPreimageIsBlowupForKummer K F X π FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping_of_cutLociAreOpen K F X π hop)
    (secondStagePiecesListedForKummer_of_offBOpen K F X π hop hL4 hPG) (upperPreimageIsBlowupForKummer_of_offBOpen K F X π hop hL4 hPG)

theorem tauDataAdmissibleForKummer_of_offBOpen (hop : CutLociAreOpen K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) : TauDataAdmissibleForKummer K F X π :=
  tauDataAdmissibleForKummer_of_secondStagePiecesListedForKummer K F X π FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping_of_cutLociAreOpen K F X π hop)
    (secondStagePiecesListedForKummer_of_offBOpen K F X π hop hL4 hPG)

end Foliation.AllRanks.Global.ListedStructures
