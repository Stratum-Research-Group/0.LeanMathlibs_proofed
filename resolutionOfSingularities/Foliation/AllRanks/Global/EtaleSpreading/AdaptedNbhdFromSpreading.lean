import Foliation.AllRanks.Global.EtaleSpreading.ConjugacyOfPrimeDivisors
import Foliation.AllRanks.Global.EtaleSpreading.CentreSpreads

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification LocalGoodness

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem adaptedNbhdExists_of_normalisationGoodSpreads (h₂ : NormalisationGoodSpreads K F X π) : AdaptedNbhdExists K F X π :=
  adaptedNeighbourhoodExists_of_clausesSpread K F X π h₂ (centreIsRootZerosSpreads K F X π) (rootDivisorsConjugateSpreads_holds K F X π)

end Foliation.AllRanks.Global.EtaleSpreading
