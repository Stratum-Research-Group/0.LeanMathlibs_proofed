import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem preGood_of_isListedPiece (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π) :
    ListedPieceIsPreGood K F X π :=
  preGood_of_isListedPiece_of_exists_good K F X π (exists_good_trivialisedAffine_of_isListedPiece K F X π hg0 hKD)

theorem isListedPiece_iff_exists_good (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (hg0 : GoodStarLocal K F X π) (hKD : TrivializedAffineKummerData K F X π)
    (hCh : GoodStarIndepOfTrivialisation K F X π) : ListedPieceIffLocallyGood K F X π :=
  isListedPiece_iff_exists_good_of_criteria K F X π (exists_good_trivialisedAffine_of_isListedPiece K F X π hg0 hKD) (isListedPiece_of_goodStar_cover K F X π hg0 hKD hCh)

end Foliation.AllRanks.Global.LocalGoodness
