import Foliation.AllRanks.Global.ListedStructures.TauBlowupCompatibility
import Foliation.AllRanks.Global.ListedStructures.ListedStructureUnionAtChartResolution

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listedStructuresGlue_of_resolutionStatements [CharZero k] (hLO : ListedEffectiveListIsOn K F X π)
    (hGl : ListedPiecesGlueRelative K F X π) (hGc : AdmissibleGluingExponentsExist.{u})
    (hL3 : FieldCriterion.ResolutionForLists K F X π) (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn)
    (hL4 : FieldCriterion.ResolutionAlongIdealIsPiece K F X π) (hL5 : FieldCriterion.ListedStructureSeesIdeals K F X π) (hop : CutLociAreOpen K F X π)
    (hPG : ListedPieceIsPreGood K F X π)
    (hL13 : FinalStagePiecesListed K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π)) : ListedStructuresGlue K F X π :=
  listedStructuresGlue_of_stages_kummerResolutionRel K F X π hLO hGl hGc hL3 hRES (firstStageExists_of_resolutionAlongIdealIsPiece_listedStructureSeesIdeals K F X π hRES hL4 hL5) (offBBookkeeping_of_cutLociAreOpen K F X π hop)
    (secondStageExists_kummerResolutionRel_of_resolutionAlongIdealIsPiece K F X π hRES hL4 (isListedPiece_restrict K F X π))
    (secondStagePiecesListedForKummer_of_offBOpen K F X π hop hL4 hPG) (blowupChoiceExistsForKummer_of_offBOpen K F X π hop hL4 hPG)
    (tauDataAdmissibleForKummer_of_offBOpen K F X π hop hL4 hPG)
    (finalStageExists_of_tauBlowupCompatible K F X π _ _ (tauBlowupCompatibleForKummer_of_offBOpen K F X π hop hL4 hPG)) hL13

end Foliation.AllRanks.Global.ListedStructures
