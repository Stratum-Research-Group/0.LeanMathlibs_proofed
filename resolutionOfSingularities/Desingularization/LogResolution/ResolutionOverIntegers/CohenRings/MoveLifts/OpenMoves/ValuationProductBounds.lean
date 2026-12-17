import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.TorusPresentationOpenMove
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem v_eq_one_of_isUnit {a : O} (ha : IsUnit a) : Vp.v a = 1 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have h := congrArg Vp.v hb
  rw [map_mul, map_one] at h
  refine le_antisymm (Vp.le_one a) ?_
  calc (1 : NNReal) = Vp.v a * Vp.v b := h.symm
    _ ≤ Vp.v a * 1 := mul_le_mul_of_nonneg_left (Vp.le_one b) zero_le
    _ = Vp.v a := mul_one _

theorem mul_ne_zero_and_v_sub_lt_v_mul {x x' L L' m ϖ ϖ' c c' : O} (hx : x ≠ 0) (hL : Vp.v L = 1) (hx' : x' - x = m * (ϖ * x))
    (hc : Vp.v (c - L) ≤ Vp.v ϖ) (hc' : Vp.v (c' - L') ≤ Vp.v ϖ') (hcc : Vp.v (c' - c) < 1)
    (hϖ : Vp.v ϖ < 1) (hϖ' : Vp.v ϖ' < 1) :
    L * x ≠ 0 ∧ Vp.v (L' * x' - L * x) < Vp.v (L * x) := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hL0 : L ≠ 0 := fun h => by rw [h, map_zero] at hL; exact zero_ne_one hL
  refine ⟨mul_ne_zero hL0 hx, ?_⟩
  have e1 : L' * x' - L * x = x * ((L' - c') + (c' - c) + (c - L) + L' * m * ϖ) := by
    linear_combination L' * hx'
  have hin : Vp.v ((L' - c') + (c' - c) + (c - L) + L' * m * ϖ) < 1 := by
    refine lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt (lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt
      (lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ?_ hcc)) (lt_of_le_of_lt hc hϖ))) ?_)
    · rw [← Valuation.map_neg, neg_sub]; exact lt_of_le_of_lt hc' hϖ'
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) hϖ
  rw [e1, map_mul, map_mul, hL, one_mul]
  have hx0 : 0 < Vp.v x := pos_iff_ne_zero.mpr (v_ne_zero hx)
  calc Vp.v x * Vp.v _ < Vp.v x * 1 := mul_lt_mul_of_pos_left hin hx0
    _ = Vp.v x := mul_one _

theorem v_sub_mul_le_max {x x' L L' m ϖ ϖ' c c' u : O} (hx : x ≠ 0) (hx' : x' - x = m * (ϖ * x))
    (hu : L' * x' = L * x * u) (hc : Vp.v (c - L) ≤ Vp.v ϖ) (hc' : Vp.v (c' - L') ≤ Vp.v ϖ') :
    Vp.v (c' - c * u) ≤ max (Vp.v ϖ) (Vp.v ϖ') := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hLu : L * u = L' * (1 + m * ϖ) := by
    apply mul_left_cancel₀ hx
    linear_combination -hu + L' * hx'
  have e1 : c' - c * u = (c' - L') + (-(L' * m * ϖ)) + (-((c - L) * u)) := by
    linear_combination -hLu
  rw [e1]
  refine le_trans (Vp.v.map_add _ _) (max_le (le_trans (Vp.v.map_add _ _) (max_le ?_ ?_)) ?_)
  · exact le_trans hc' (le_max_right _ _)
  · rw [Valuation.map_neg, map_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (Vp.le_one _)) (le_max_left _ _)
  · rw [Valuation.map_neg, map_mul]
    exact le_trans (mul_le_of_le_one_right zero_le (Vp.le_one _)) (le_trans hc (le_max_left _ _))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves
