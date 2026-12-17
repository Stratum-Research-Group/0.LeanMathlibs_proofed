import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNbhdFromSpreading
import Foliation.AllRanks.Global.EtaleSpreading.GoodOpenNeighbourhood

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification LocalGoodness

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem adaptedNbhdExists (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) : AdaptedNbhdExists K F X π :=
  adaptedNbhdExists_of_normalisationGoodSpreads K F X π (normalisationGoodSpreads_holds K F X π)

end Foliation.AllRanks.Global.EtaleSpreading
