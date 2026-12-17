import Foliation.AllRanks.Global.ListedStructures.GluingWithFinalStage
import Foliation.AllRanks.Global.ListedStructures.InvariantInterpolationProof
import Foliation.AllRanks.Global.ListedStructures.EffectiveListIdeals
import Foliation.AllRanks.Global.JoinOfModels.GluingListedPieces
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesFromInvariance
import Foliation.AllRanks.Global.JoinOfModels.GluingIdealInvariantOfPreGood
import Foliation.AllRanks.Global.JoinOfModels.AdmissibleGluingChoices
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence
import Foliation.AllRanks.Global.LocalGoodness.PiGeneratorsAway
import Foliation.AllRanks.Global.LocalGoodness.KummerChartAway
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria
import Foliation.AllRanks.Global.LocalGoodness.PreGoodOfListedPiece
import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupListedPiece
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceLemmasOfGoodStarProperties
import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints
import Foliation.AllRanks.Global.LocalGoodness.FinerCovers
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.FieldCriterion.ListResolutionAssembly
import Foliation.AllRanks.Global.LocalGoodness.ValuationExtensionAlongEtale
import Foliation.AllRanks.Global.InvariantIdeals.CollectedUnconditional
import Foliation.AllRanks.Global.InvariantIdeals.Collected

noncomputable section

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification LocalGoodness

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listedPiecesGlueRelative_of_preGood_blowup [CharZero k]
    (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) (h6e : InvariantIdeals.InvariantIdealStableOnEveryCover.{u}) : ListedPiecesGlueRelative K F X π := by
  intro hS ff
  have hg0 : GoodStarLocal K F X π := goodStarLocal_holds
  have hg1 : GoodStarFinerCover K F X π := isGoodProjectiveAdmissibleCover_of_finerCover InvariantIdeals.finerCoverGood
  have hg2 : GoodStarEtaleDescent K F X π := goodStarEtaleDescent K F X π
  have hKD : TrivializedAffineKummerData K F X π := EtaleSpreading.isKummerDatum_of_trivAffine
  have hLoc : GoodStarKummerChartLocal K F X π :=
    goodStarKummerChartLocal_of_goodStarLocal K F X π hg0 hKD (kummerChartAwayEq_of_trivializedAffineKummerData K F X π hKD) (piGeneratorsAwaySpan K F X π)
  have hMono : ListedPieceOfDominates K F X π := listedPieceOfDominates_of_goodStar hg0 hg1 hg2
  have h3a : NormalizedBlowupOfListedPiece K F X π := normalizedBlowupOfListedPiece_of_goodStar_kummerData hP1 hg0 hg1 hg2 hKD
  have hPG : ListedPieceIsPreGood K F X π := preGood_of_isListedPiece K F X π hg0 hKD
  have hAb : JoinOfModels.MidCentredInListedOpen K F X π :=
    JoinOfModels.midCentredInListedOpen_of_invariance h3a hMono (JoinOfModels.gluingIdealIsInvariant_of_preGood_of_isIntegralClosureStable K F X π hPG h6e)
  exact JoinOfModels.listedPiecesGlueRel_of_kummerLocal_of_mono_of_midCentred hLoc hMono hAb hS ff

theorem listedStructuresGlue_of_rootStackResolutionInCharts (hRES : Stages.RootStackResolutionInCharts k E FieldCriterion.goodAdmissibleCoverFn) :
    ListedStructuresGlue K F X π := by
  intro hS
  haveI : CharZero k := hS.2.1
  have hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u} := InvariantIdeals.nblInvariant_preGood
  have h6e : InvariantIdeals.InvariantIdealStableOnEveryCover.{u} := InvariantIdeals.invariant_isIntegralClosureStable_everyCover
  have hg0 : GoodStarLocal K F X π := goodStarLocal_holds
  have hg1 : GoodStarFinerCover K F X π := isGoodProjectiveAdmissibleCover_of_finerCover InvariantIdeals.finerCoverGood
  have hg2 : GoodStarEtaleDescent K F X π := goodStarEtaleDescent K F X π
  have hKD : TrivializedAffineKummerData K F X π := EtaleSpreading.isKummerDatum_of_trivAffine
  have h3a : NormalizedBlowupOfListedPiece K F X π := normalizedBlowupOfListedPiece_of_goodStar_kummerData hP1 hg0 hg1 hg2 hKD
  have hPG : ListedPieceIsPreGood K F X π := preGood_of_isListedPiece K F X π hg0 hKD
  have hL3 : FieldCriterion.ResolutionForLists K F X π := FieldCriterion.resolutionForLists_holds' K F X π
  exact listedStructuresGlue_of_namedStatements K F X π (effectiveList_isEffectiveOn K F X π)
    (listedPiecesGlueRelative_of_preGood_blowup K F X π hP1 h6e) JoinOfModels.admissibleGluingExponentsExist hL3 hRES
    (FieldCriterion.resolutionAlongIdealIsPiece_of_resolutionForLists K F X π hL3) (FieldCriterion.listedStructureSeesIdeals_of_resolutionForLists K F X π hL3) hPG
    (listedPieceOfListLE_of_goodStar hg0 hg1 hg2) (listedPiece_union_of_goodStarLocal K F X π hg0 hKD)
    (invariantInterpolation_of_blowupListed_preGood_stable K F X π h3a hPG h6e) hS

end Foliation.AllRanks.Global.ListedStructures

end
