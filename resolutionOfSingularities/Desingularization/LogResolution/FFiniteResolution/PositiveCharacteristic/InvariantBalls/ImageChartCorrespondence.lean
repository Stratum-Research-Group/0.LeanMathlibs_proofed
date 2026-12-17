import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ImageCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.IntermediateFieldFG
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem pointIsValuation : PointIsValuation k := by
  intro K _ _ η hR
  have hmem : ∀ x, x ∈ η.R := fun x => hR ▸ Algebra.mem_top
  refine ⟨{ toFun := fun f => (η.v f).toNNReal
            map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ },
    fun f => Real.coe_toNNReal _ (η.nonneg f), ?_⟩
  · show (η.v 0).toNNReal = 0
    rw [(η.supp 0 (hmem 0)).2 (fun h => h.2.1 rfl)]; simp
  · show (η.v 1).toNNReal = 1
    rw [η.one]; simp
  · intro x y
    show (η.v (x * y)).toNNReal = (η.v x).toNNReal * (η.v y).toNNReal
    rw [η.mul x (hmem x) y (hmem y), Real.toNNReal_mul (η.nonneg x)]
  · intro x y
    show (η.v (x + y)).toNNReal ≤ max (η.v x).toNNReal (η.v y).toNNReal
    exact (Real.toNNReal_le_toNNReal (η.add x (hmem x) y (hmem y))).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le
  · intro c hc
    show (η.v (algebraMap k K c)).toNNReal = 1
    have h1 := η.triv c
    have h2 := η.triv c⁻¹
    have hm : η.v (algebraMap k K c) * η.v (algebraMap k K c⁻¹) = 1 := by
      rw [← η.mul _ (hmem _) _ (hmem _), ← map_mul, mul_inv_cancel₀ hc, map_one, η.one]
    have h0 := η.nonneg (algebraMap k K c)
    have h0' := η.nonneg (algebraMap k K c⁻¹)
    have : η.v (algebraMap k K c) = 1 := le_antisymm h1 (by nlinarith)
    rw [this]; simp

theorem essFiniteTypeOfIntermediateField : EssFiniteTypeOfIntermediateField k := by
  intro K _ _ hK K₀
  have := hK
  exact IntermediateField.essFiniteType_iff.2 (MonomialCoordinates.intermediateField_fg K₀)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
