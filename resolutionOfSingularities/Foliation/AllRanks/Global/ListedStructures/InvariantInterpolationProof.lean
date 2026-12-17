import Foliation.AllRanks.Global.ListedStructures.InterpolationIdealInvariance
import Foliation.AllRanks.Global.ListedStructures.OffBBookkeepingOpenness

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem invariantInterpolation_of_blowupListed_preGood_sumInvariant (h3a : NormalizedBlowupOfListedPiece K F X π) (hPG : ListedPieceIsPreGood K F X π)
    (h7b : InvariantIdeals.InvariantIdealSumMul.{u}) : InvariantInterpolation K F X π :=
  invariantInterpolation_of_betaIdeal_sumInvariant K F X π FieldCriterion.frameReducedIdealIsIdeal_holds h3a hPG h7b

theorem invariantInterpolation_of_blowupListed_preGood_stable (h3a : NormalizedBlowupOfListedPiece K F X π) (hPG : ListedPieceIsPreGood K F X π)
    (h6e : InvariantIdeals.InvariantIdealStableOnEveryCover.{u}) : InvariantInterpolation K F X π :=
  invariantInterpolation_of_blowupListed_preGood_sumInvariant K F X π h3a hPG (InvariantIdeals.invariantIdealSumMul_of_invariantIdealStableOnEveryCover h6e)

end Foliation.AllRanks.Global.ListedStructures
