import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CenteredPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
open NNReal Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation

noncomputable def realValuation {K : Type u} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V] :
    Valuation K ℝ≥0 :=
  ((IsDiscreteValuationRing.maximalIdeal V).valuation K).map
    ⟨WithZeroMulInt.toNNReal (ne_zero_of_lt ValuativeCriterion.nnreal_one_lt_two),
      (WithZeroMulInt.toNNReal_strictMono ValuativeCriterion.nnreal_one_lt_two).monotone⟩

theorem realValuation_le_one_iff {K : Type u} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V] (x : K) :
    realValuation V x ≤ 1 ↔ x ∈ V := by
  have h := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion.realValuation_le_one_iff (A := V) x
  change ((realValuation V x : ℝ≥0) : ℝ) ≤ 1 ↔ _ at h
  rw [← NNReal.coe_le_coe, NNReal.coe_one, h]
  exact ⟨fun ⟨a, e⟩ => e ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

theorem realValuation_lt_one {K : Type u} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V] {x : K}
    (hx : x ≠ 0) (h : V.valuation x < 1) : realValuation V x < 1 := by
  have hi := ValuativeCriterion.inv_not_mem_of_valuation_lt_one hx h
  rw [← realValuation_le_one_iff V, not_le] at hi
  have e : realValuation V x * realValuation V x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  rw [not_lt] at hc
  have := one_lt_mul_of_le_of_lt hc hi
  rw [e] at this
  exact lt_irrefl _ this

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation
