import Foliation.AllRanks.Global.ListedStructures.SecondStageForKummer
import Foliation.AllRanks.Global.ListedStructures.TauBlowupOverMiddle

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem tauBlowupCompatible_of (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (h11 : SecondStagePiecesListed K F X π RC) : TauBlowupCompatible K F X π RC :=
  tauBlowupCompatible_of_tauBlowupAgreesBelowEight K F X π RC hβ h9 h11 (tauBlowupMiddle_of K F X π RC hβ h9)

theorem tauBlowupMiddleForKummer_of_offBOpen (hop : CutLociAreOpen K F X π) : TauBlowupAgreesBelowEight K F X π (kummerResolutionRel K F X π) :=
  tauBlowupMiddle_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping_of_cutLociAreOpen K F X π hop)

theorem tauBlowupCompatibleForKummer_of_offBOpen (hop : CutLociAreOpen K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) : TauBlowupCompatibleForKummer K F X π :=
  tauBlowupCompatible_of K F X π _ FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping_of_cutLociAreOpen K F X π hop)
    (secondStagePiecesListedForKummer_of_offBOpen K F X π hop hL4 hPG)

end Foliation.AllRanks.Global.ListedStructures
