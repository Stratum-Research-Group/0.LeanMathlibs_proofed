import Foliation.AllRanks.Global.ListedStructures.GluingWithOffBOpenness
import Foliation.AllRanks.Global.ListedStructures.FinalStagePieces

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem finalStagePiecesListedForKummer_of (hL3 : FieldCriterion.ResolutionForLists K F X π) (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π)
    (hPG : ListedPieceIsPreGood K F X π) (hL2a : ListedPieceOfListLE K F X π) (hL3c : ListedPieceUnion K F X π)
    (hL6b : InvariantInterpolation K F X π) : FinalStagePiecesListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π) :=
  finalStagePiecesListedForKummer_of_summary K F X π hL3 (tauDataAdmissibleForKummer_of_preGood K F X π hL4 hPG)
    (upperRegionListed_of_offBBookkeeping K F X π FieldCriterion.frameReducedIdealIsIdeal_holds (offBBookkeeping K F X π))
    (tauBlowupCompatibleForKummer_of_preGood K F X π hL4 hPG) (secondStagePiecesListedForKummer_of_preGood K F X π hL4 hPG) hL2a hL3c hPG hL6b

theorem listedStructuresGlue_of_namedStatements [CharZero k] (hLO : ListedEffectiveListIsOn K F X π)
    (hGl : ListedPiecesGlueRelative K F X π) (hGc : AdmissibleGluingExponentsExist.{u})
    (hL3 : FieldCriterion.ResolutionForLists K F X π) (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn)
    (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hL5 : FieldCriterion.ListedStructureSeesIdeals K F X π) (hPG : ListedPieceIsPreGood K F X π)
    (hL2a : ListedPieceOfListLE K F X π) (hL3c : ListedPieceUnion K F X π) (hL6b : InvariantInterpolation K F X π) :
    ListedStructuresGlue K F X π :=
  listedStructuresGlue_of_resolutionStatements_offBOpen K F X π hLO hGl hGc hL3 hRES hL4 hL5 hPG
    (finalStagePiecesListedForKummer_of K F X π hL3 hL4 hPG hL2a hL3c hL6b)

end Foliation.AllRanks.Global.ListedStructures
