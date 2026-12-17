import Foliation.AllRanks.Global.JoinOfModels.GluingIdealInvariance
import Foliation.AllRanks.Global.InvariantIdeals.InvertibleIdealsInvariant
import Foliation.AllRanks.Global.InvariantIdeals.InvariantIdealSumsProducts
import Foliation.AllRanks.Global.FieldCriterion.CosupportOverBInZ

namespace Foliation.AllRanks.Global.JoinOfModels
open Desingularization.LogRegularModels Compat.Torification

universe u

section
variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)
  (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem gluingIdealIsInvariant_of_preGood (hPG : LocalGoodness.ListedPieceIsPreGood K F X π) (h7b : InvariantIdeals.InvariantIdealSumMul.{u}) : GluingIdealIsInvariant K F X π :=
  gluingIdealIsInvariant_of_cosupport K F X π hPG InvariantIdeals.invertible_invariant h7b (FieldCriterion.cosuppInZOfCosuppOverBoundary K F X π)

theorem gluingIdealIsInvariant_of_preGood_of_isIntegralClosureStable (hPG : LocalGoodness.ListedPieceIsPreGood K F X π) (h6e : InvariantIdeals.InvariantIdealStableOnEveryCover.{u}) :
    GluingIdealIsInvariant K F X π :=
  gluingIdealIsInvariant_of_preGood K F X π hPG (InvariantIdeals.invariantIdealSumMul_of_invariantIdealStableOnEveryCover h6e)

end

end Foliation.AllRanks.Global.JoinOfModels
