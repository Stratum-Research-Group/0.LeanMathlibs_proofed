import Foliation.AllRanks.Global.Assembly.LocalRhoOfLocalLemmas
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.LocalGoodness.ChangeOfTrivialization
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria
import Foliation.AllRanks.Global.LocalGoodness.EmptyListIsListedPieceFromAdapted
import Foliation.AllRanks.Global.LocalGoodness.TrivialisedAffineKummerData
import Foliation.AllRanks.Global.LocalGoodness.KummerChartAddition
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover
import Foliation.AllRanks.Global.EtaleSpreading.DataZeroIsPrimeDivisor

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem existsListedPieceInEverySetting_of_basicLemmas
    (hg0 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), LocalGoodness.GoodStarLocal K F X π)
    (hg1 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), LocalGoodness.GoodStarFinerCover K F X π)
    (hg2 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), LocalGoodness.GoodStarEtaleDescent K F X π)
    (hTs : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)), LocalGoodness.TsharpLocalToGlobal K F)
    (hL11 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdExists K F X π)
    (hL13 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdPointsAreStrongVG K F X π)
    (hL14 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdIsPreGood K F X π)
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π) :
    ExistsListedPieceInEverySetting.{u} := by
  have key : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K),
      LocalGoodness.EmptyListIsListedPiece K F X π ∧ LocalGoodness.ListedPieceChangeOfFrame K F X π ∧ LocalGoodness.ListedPieceExtendByZero K F X π := by
    intro k E _ _ _ K F X π
    have hKD : LocalGoodness.TrivializedAffineKummerData K F X π := EtaleSpreading.isKummerDatum_of_trivAffine
    have hCh : LocalGoodness.GoodStarIndepOfTrivialisation K F X π :=
      LocalGoodness.goodStarIndepOfTrivialisation_of_finerCover_etaleDescent_kummerData_localToGlobal (hg1 k E K F X π) (hg2 k E K F X π) hKD (hTs k E K F)
    have hL0a : LocalGoodness.ListedPieceOfGoodStarCover K F X π := LocalGoodness.isListedPiece_of_goodStar_cover K F X π (hg0 k E K F X π) hKD hCh
    have hL5 : LocalGoodness.EmptyListIsListedPiece K F X π := LocalGoodness.emptyListIsListedPiece_of_goodStarCover (hL14 k E K F X π) hL0a
    have hL6 : LocalGoodness.ListedPieceChangeOfFrame K F X π :=
      LocalGoodness.frameChange_isListedPiece (EtaleSpreading.adaptedNeighbourhood_centreStructure K F X π) (EtaleSpreading.badLocusClosedInCentre K F X π) hL0a (hg1 k E K F X π)
    have hAdd : LocalGoodness.KummerChartGoodStarOffBoundary K F X π :=
      LocalGoodness.isGoodProjectiveAdmissibleCover_frameKummerChart_off_residualLocus K F X π hKD (by intro A P r' t G m h e; exact KummerCharts.kummerChart_isAdmissibleCover K A P G m h e) hL5
        (hg1 k E K F X π)
    exact ⟨hL5, hL6, LocalGoodness.listedPiece_extendByZero_of_goodStarLocal K F X π (hg0 k E K F X π) hKD hAdd⟩
  exact existsListedPieceInEverySetting_of_localLemmas (fun k E _ _ _ K F X π => (key k E K F X π).1) hL11 hL13
    (fun k E _ _ _ K F X π => (key k E K F X π).2.1) (fun k E _ _ _ K F X π => (key k E K F X π).2.2) hP4

end Foliation.AllRanks.Global.Assembly
