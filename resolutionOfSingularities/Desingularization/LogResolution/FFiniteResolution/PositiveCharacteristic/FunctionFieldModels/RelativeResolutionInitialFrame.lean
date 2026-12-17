import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

theorem effectiveDimension_toNat_le_of_trdeg_le {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (n : ℕ)
    (h : Algebra.trdeg k K ≤ n) : G.effectiveDimension.toNat ≤ n := by
  unfold TorusGrading.effectiveDimension
  have hn : (n : Cardinal) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0 (n := n)
  have hsub : Algebra.trdeg k (IntermediateField.adjoin k (G.pc 0 : Set K)) ≤ Algebra.trdeg k K :=
    trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective
  have hK : Algebra.trdeg k K < Cardinal.aleph0 := lt_of_le_of_lt h hn
  calc (Algebra.trdeg k (IntermediateField.adjoin k (G.pc 0 : Set K))).toNat
      ≤ (Algebra.trdeg k K).toNat := Cardinal.toNat_le_toNat hsub hK
    _ ≤ (n : Cardinal).toNat := Cardinal.toNat_le_toNat h hn
    _ = n := Cardinal.toNat_natCast n

theorem relativeConditionOfInitialFrame_of_hasRelativeResolution (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) (h : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.HasRelativeResolutionOfEffectiveDimLE k n) : RelativeConditionOfInitialFrame k n := by
  intro K _ _ F hp ht
  exact h ⟨K, 0, F, trivialChain F, hp⟩ (effectiveDimension_toNat_le_of_trdeg_le F.G n ht)

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
