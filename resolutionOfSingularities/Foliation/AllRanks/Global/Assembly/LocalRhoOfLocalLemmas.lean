import Foliation.AllRanks.Global.Assembly.TrivialisedKummerModelStatements
import Foliation.AllRanks.Global.DimensionInduction.InductionOnDimension
import Foliation.AllRanks.Global.DimensionInduction.GluingCompactPieces
import Foliation.AllRanks.Global.DimensionInduction.LocalStep
import Foliation.AllRanks.Global.DimensionInduction.UnionOfListedStructures
import Foliation.AllRanks.Global.DimensionInduction.RelativeTheoremBridge
import Foliation.AllRanks.Global.EtaleSpreading.RelativeBridge
import Foliation.AllRanks.Global.EtaleSpreading.BadLocusIsFrame
import Foliation.AllRanks.Global.EtaleSpreading.RelativeResolutionFromBridge
import Foliation.AllRanks.Local.Assembly.AllRanksProved

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem existsListedPieceInEverySetting_of_localLemmas
    (hL5 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), LocalGoodness.EmptyListIsListedPiece K F X π)
    (hL11 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdExists K F X π)
    (hL13 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdPointsAreStrongVG K F X π)
    (hL6 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), LocalGoodness.ListedPieceChangeOfFrame K F X π)
    (hL3d : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), LocalGoodness.ListedPieceExtendByZero K F X π)
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π) :
    ExistsListedPieceInEverySetting.{u} := by
  intro k E _ _ _ K F X π
  have h1a : DimensionInduction.BadLocusIsClosedFrame K F X π := DimensionInduction.badLocusIsClosedFrame_of_pointForm K F X π (EtaleSpreading.badLocusClosedInCentre K F X π)
  have hT1 : DimensionInduction.RelativeResolutionExistsAtFrame K F X π := DimensionInduction.relativeResolutionAtFrameOfGlobal K F X π
    (fun AX => EtaleSpreading.relativeResolutionExists_of_bridge K F AX π (EtaleSpreading.relativeSituationOfFrame K F AX π) Local.Assembly.relativeUniformization_holds)
  exact DimensionInduction.existsListedPieceByDimensionInduction
    (DimensionInduction.listedPieceOfEmptyBadLocus K F X π (hL5 k E K F X π))
    (DimensionInduction.listedStructureNearPointOfInputs hT1 (DimensionInduction.adaptedNeighborhoodExists_of_pointForm K F X π (hL11 k E K F X π)) (hL13 k E K F X π) h1a
      (hL6 k E K F X π))
    (DimensionInduction.listedPieceOfCompactCoverOfInputs (DimensionInduction.listedStructureUnion_of_effective K F X π (hP4 k E K F X π)) (hL3d k E K F X π) h1a)

end Foliation.AllRanks.Global.Assembly
