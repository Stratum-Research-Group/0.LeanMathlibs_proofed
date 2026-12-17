import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S' : Scheme.{u}}
  [IsIntegral S'] (M' : FunctionFieldModel S' k K)

theorem stalkToField_stalkEquivPoint_symm (w : S') (r : M'.point w) : stalkToField M' w ((stalkEquivPoint M' w).symm r) = (r : K) :=
  congrArg Subtype.val ((stalkEquivPoint M' w).apply_symm_apply r)

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
