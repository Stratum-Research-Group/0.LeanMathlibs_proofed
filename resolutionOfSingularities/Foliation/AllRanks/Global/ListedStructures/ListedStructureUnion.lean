import Foliation.AllRanks.Global.ListedStructures.ListedStructureUnionReduction
import Foliation.AllRanks.Global.Stages.ChartFormAssembly
import Foliation.AllRanks.Global.Stages.BaseChangeMoveTransformsJoinProved

universe u

namespace Foliation.AllRanks.Global.ListedStructures

theorem listedStructuresGlue_forall_of_baseChangeMoveTransformsJoin
    (hBC : Stages.BaseChangeMoveTransformsJoin.{u}) :
    ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
      (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructuresGlue K F X π := by
  intro k E _ _ _ K F X π
  exact listedStructuresGlue_of_rootStackResolutionInCharts K F X π (Stages.rootStackResolutionInCharts_goodPP1_of_baseChangeMoveTransformsJoin hBC)

theorem rootStackResolutionInCharts_goodPP1 {k E : Type u} [Field k] [Field E] [Algebra k E] :
    Stages.RootStackResolutionInCharts k E (Stages.goodFnOfIsGood (k := k) (E := E)) :=
  Stages.rootStackResolutionInCharts_goodPP1_of_baseChangeMoveTransformsJoin Stages.baseChangeMoveTransformsJoin

theorem listedStructuresGlue_forall : ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K), ListedStructuresGlue K F X π :=
  listedStructuresGlue_forall_of_baseChangeMoveTransformsJoin Stages.baseChangeMoveTransformsJoin

end Foliation.AllRanks.Global.ListedStructures
