import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RealValuationMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosure
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RealValuationMaximalIdealSupplement
open IsLocalRing NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.exists_mem_maximalIdeal_mul_eq_of_realValuation_lt {K : Type u} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V] {z1 z2 : V}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V (z1 : K) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V (z2 : K)) : ∃ y ∈ maximalIdeal V, z1 = y * z2 := by
  have hz2 : (z2 : K) ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact absurd h (not_lt.2 (by positivity))
  have hv2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V (z2 : K) ≠ 0 := fun e => hz2 ((Valuation.zero_iff _).1 e)
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation V ((z1 : K) / z2) < 1 := by
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.2 hv2)).2 h
  have hmem : (z1 : K) / z2 ∈ V := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.realValuation_le_one_iff V _).1 hlt.le
  refine ⟨⟨_, hmem⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.realValuation_lt_one_iff_mem_maximalIdeal V ⟨_, hmem⟩).1 hlt, ?_⟩
  apply Subtype.ext
  show (z1 : K) = (z1 : K) / z2 * z2
  rw [div_mul_cancel₀ _ hz2]

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RealValuationMaximalIdealSupplement
