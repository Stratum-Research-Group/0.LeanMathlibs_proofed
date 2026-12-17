import Foliation.AllRanks.Global.LocalGoodness.EffectiveListsBound
import Foliation.AllRanks.Global.LocalGoodness.EmptyListIsListedPieceFromAdapted
import Foliation.AllRanks.Global.LocalGoodness.TsharpLocalToGlobal
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.FieldCriterion.FrameBetaIsIdeal

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Desingularization.LogRegularModels.Model k K}
  {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem dominationChartStep_of_finerCover_etaleDescent (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π) : ListDominationOnChart K F X π :=
  dominationChartStep_of_finerCover_etaleDescent_kummerData hg1 hg2 EtaleSpreading.isKummerDatum_of_trivAffine (tsharpLocalToGlobal K F)

theorem listedPieceOfDominates_of_goodStar (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π) : ListedPieceOfDominates K F X π :=
  listedPieceOfDominates_of_goodStar_kummerData hg0 hg1 hg2 EtaleSpreading.isKummerDatum_of_trivAffine (tsharpLocalToGlobal K F)

theorem listedPieceOfListLE_of_goodStar (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π) : ListedPieceOfListLE K F X π :=
  listedPieceOfListLE_of_goodStar_kummerData hg0 hg1 hg2 EtaleSpreading.isKummerDatum_of_trivAffine (tsharpLocalToGlobal K F)

theorem effectiveListIsListedPiece_of_goodStar (hg0 : GoodStarLocal K F X π) (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π) : EffectiveListIsListedPiece K F X π :=
  effectiveListIsListedPiece_of_dominates FieldCriterion.frameReducedIdealIsIdeal_holds (listedPieceOfDominates_of_goodStar hg0 hg1 hg2)

theorem emptyListKummerChartGoodStar_of_goodStar (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) (hg0 : GoodStarLocal K F X π)
    (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π) : NormalizationGoodOnAdaptedNbhd K F X π :=
  emptyListKummerChartGoodStar_of_goodStarLocal_changeTriv h4 hg0 EtaleSpreading.isKummerDatum_of_trivAffine
    (goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal hg1 hg2 EtaleSpreading.isKummerDatum_of_trivAffine (tsharpLocalToGlobal K F))

theorem emptyListIsListedPiece_of_goodStar (h4 : EtaleSpreading.AdaptedNbhdIsPreGood K F X π) (hg0 : GoodStarLocal K F X π)
    (hg1 : GoodStarFinerCover K F X π) (hg2 : GoodStarEtaleDescent K F X π) : EmptyListIsListedPiece K F X π :=
  emptyListIsListedPiece_of_goodStarCover h4 (isListedPiece_of_goodStar_cover K F X π hg0 EtaleSpreading.isKummerDatum_of_trivAffine
    (goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal hg1 hg2 EtaleSpreading.isKummerDatum_of_trivAffine (tsharpLocalToGlobal K F)))

end Foliation.AllRanks.Global.LocalGoodness
