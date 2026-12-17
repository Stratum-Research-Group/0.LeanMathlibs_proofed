import Foliation.AllRanks.Global.Assembly.LocalRhoOfBasicLemmas
import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints
import Foliation.AllRanks.Global.LocalGoodness.FinerCovers
import Foliation.AllRanks.Global.LocalGoodness.ValuationExtensionAlongEtale
import Foliation.AllRanks.Global.LocalGoodness.TsharpLocalToGlobal
import Foliation.AllRanks.Global.InvariantIdeals.FinerCoverGoodProof

universe u

namespace Foliation.AllRanks.Global.Assembly

theorem existsListedPieceInEverySetting_of_adaptedLemmas_gRho
    (hL11 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdExists K F X π)
    (hL13 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdPointsAreStrongVG K F X π)
    (hL14 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), EtaleSpreading.AdaptedNbhdIsPreGood K F X π)
    (hP4 : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructures.ListedStructuresGlue K F X π) :
    ExistsListedPieceInEverySetting.{u} :=
  existsListedPieceInEverySetting_of_basicLemmas
    (fun _ _ _ _ _ _ _ _ _ => LocalGoodness.goodStarLocal_holds)
    (fun _ _ _ _ _ _ _ _ _ => LocalGoodness.isGoodProjectiveAdmissibleCover_of_finerCover InvariantIdeals.finerCoverGood)
    (fun _ _ _ _ _ K F X π => LocalGoodness.goodStarEtaleDescent K F X π)
    (fun _ _ _ _ _ K F => LocalGoodness.tsharpLocalToGlobal K F)
    hL11 hL13 hL14 hP4

end Foliation.AllRanks.Global.Assembly
