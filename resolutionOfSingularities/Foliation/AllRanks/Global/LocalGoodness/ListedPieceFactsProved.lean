import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints
import Foliation.AllRanks.Global.LocalGoodness.FinerCovers
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverGoodProof
import Foliation.AllRanks.Global.LocalGoodness.ValuationExtensionAlongEtale
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceLemmasOfGoodStarProperties
import Foliation.AllRanks.Global.LocalGoodness.PreGoodOfListedPiece
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence
import Foliation.AllRanks.Global.LocalGoodness.PiGeneratorsAway
import Foliation.AllRanks.Global.LocalGoodness.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.LocalGoodness.FrameChangeSupports
import Foliation.AllRanks.Global.LocalGoodness.KummerChartAddition
import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupListedPieceWithoutTsharp
import Foliation.AllRanks.Global.LocalGoodness.NormalizedBlowupListedPiece
import Foliation.AllRanks.Global.EtaleSpreading.DataZeroIsPrimeDivisor
import Foliation.AllRanks.Global.EtaleSpreading.BadLocusIsFrame
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Desingularization.LogRegularModels.Model k K}
  {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem goodStar_finerCover : GoodStarFinerCover K F X π := isGoodProjectiveAdmissibleCover_of_finerCover InvariantIdeals.finerCoverGood

theorem goodStar_change_trivialisation : GoodStarIndepOfTrivialisation K F X π :=
  goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal goodStar_finerCover (goodStarEtaleDescent K F X π) EtaleSpreading.isKummerDatum_of_trivAffine (tsharpLocalToGlobal K F)

theorem kummerChart_away : KummerChartAwayEq K F X π := kummerChartAwayEq_of_trivializedAffineKummerData K F X π EtaleSpreading.isKummerDatum_of_trivAffine

theorem goodStar_local : GoodStarKummerChartLocal K F X π :=
  goodStarKummerChartLocal_of_goodStarLocal K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine kummerChart_away (piGeneratorsAwaySpan K F X π)

theorem listedPiece_zariskiGoodCovers : ListedPieceLocallyGoodCover K F X π := exists_good_trivialisedAffine_of_isListedPiece K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine

theorem listedPiece_preGood : ListedPieceIsPreGood K F X π :=
  preGood_of_isListedPiece K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine

theorem listedPiece_of_goodStar_cover : ListedPieceOfGoodStarCover K F X π :=
  isListedPiece_of_goodStar_cover K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine goodStar_change_trivialisation

theorem listedPiece_iff_local_goodCover : ListedPieceIffLocallyGood K F X π := isListedPiece_iff_exists_good_of_criteria K F X π listedPiece_zariskiGoodCovers listedPiece_of_goodStar_cover

theorem goodStar_of_dominates_chart : ListDominationOnChart K F X π :=
  dominationChartStep_of_finerCover_etaleDescent goodStar_finerCover (goodStarEtaleDescent K F X π)

theorem listedPiece_of_dominates : ListedPieceOfDominates K F X π :=
  listedPieceOfDominates_of_goodStar goodStarLocal_holds goodStar_finerCover (goodStarEtaleDescent K F X π)

theorem listedPiece_of_le : ListedPieceOfListLE K F X π :=
  listedPieceOfListLE_of_goodStar goodStarLocal_holds goodStar_finerCover (goodStarEtaleDescent K F X π)

theorem listedPiece_effective_list : EffectiveListIsListedPiece K F X π :=
  effectiveListIsListedPiece_of_goodStar goodStarLocal_holds goodStar_finerCover (goodStarEtaleDescent K F X π)

theorem listedPiece_union : ListedPieceUnion K F X π := listedPiece_union_of_goodStarLocal K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine

theorem frameChange_supports_units : FrameChangeUnitsOffResidualLocus K F X π :=
  frameChangeUnitsOffResidualLocus (EtaleSpreading.adaptedNeighbourhood_centreStructure K F X π) (EtaleSpreading.badLocusClosedInCentre K F X π)

theorem listedPiece_changeFrame : ListedPieceChangeOfFrame K F X π :=
  frameChange_isListedPiece (EtaleSpreading.adaptedNeighbourhood_centreStructure K F X π) (EtaleSpreading.badLocusClosedInCentre K F X π) listedPiece_of_goodStar_cover goodStar_finerCover

theorem listedPiece_emptyList_of_adapted_preGood (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) : EmptyListIsListedPiece K F X π :=
  emptyListIsListedPiece_of_goodStarCover h4 listedPiece_of_goodStar_cover

theorem normalisation_goodStar_of_adapted_preGood (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) : NormalizationGoodOnAdaptedNbhd K F X π :=
  emptyListKummerChartGoodStar_of_goodStarCover h4 listedPiece_of_goodStar_cover

theorem kummerChart_goodStar_offB_of_adapted_preGood (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) : KummerChartGoodStarOffBoundary K F X π :=
  isGoodProjectiveAdmissibleCover_frameKummerChart_off_residualLocus K F X π EtaleSpreading.isKummerDatum_of_trivAffine
    (by intro A P r' t G m h e; exact KummerCharts.kummerChart_isAdmissibleCover K A P G m h e)
    (listedPiece_emptyList_of_adapted_preGood h4) goodStar_finerCover

theorem listedPiece_extendByZero_of_adapted_preGood (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) : ListedPieceExtendByZero K F X π :=
  listedPiece_extendByZero_of_goodStarLocal K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine (kummerChart_goodStar_offB_of_adapted_preGood h4)

theorem listedPiece_invariantBlowup_of_invariantMoves (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) : NormalizedBlowupOfListedPiece K F X π :=
  normalizedBlowupOfListedPiece_of_finerCover_etaleDescent_kummerData hP1 goodStar_finerCover (goodStarEtaleDescent K F X π) EtaleSpreading.isKummerDatum_of_trivAffine

theorem invariantBlowup_moduleSpan_of_invariantMoves (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) : NormalizedBlowupTsharpEqSpan K F X π :=
  normalizedBlowupTsharpEqSpan_of_goodStarLocal_kummerData hP1 goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine

theorem invariantBlowup_listedPiece_of_invariantMoves (hP1 : InvariantIdeals.NormalizedBlowupOfInvariantPreGood.{u}) : NormalizedBlowupIsListedPiece K F X π :=
  normalizedBlowupIsListedPiece_of_goodStar_kummerData hP1 goodStarLocal_holds goodStar_finerCover (goodStarEtaleDescent K F X π) EtaleSpreading.isKummerDatum_of_trivAffine

end Foliation.AllRanks.Global.LocalGoodness
