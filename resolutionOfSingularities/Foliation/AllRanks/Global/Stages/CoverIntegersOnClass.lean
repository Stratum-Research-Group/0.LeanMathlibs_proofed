import Foliation.AllRanks.Global.Stages.OneStepAssembly
import Foliation.AllRanks.Global.Stages.ChartCoverByKinds

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

universe u

theorem hasChartInputCover_reciprocalsCommonDenominator_factorial (v : List ℚ) : HasChartInputCover.{u} v (reciprocalsCommonDenominator v) (reciprocalsCommonDenominator v).factorial := by
  intro M _ Δ hD q hq hnot
  rcases lowInv_nhd_or_inv_eq Δ hD q hq v hnot with hk2 | ⟨hR, hv⟩
  · exact Or.inl hk2
  · right
    obtain ⟨h, hh, Dh, hc, ci, hci, hw, hN⟩ := exists_rootPiece_chart Δ v hD q hq hR hv
    exact ⟨hR, hv, h, hh, Dh, hc, ci, hci, hw, hN⟩

theorem reciprocalsCommonDenominator_replicate_one_append (k : ℕ) (v : List ℚ) : reciprocalsCommonDenominator (List.replicate k (1 : ℚ) ++ v) = reciprocalsCommonDenominator v := by
  unfold reciprocalsCommonDenominator
  congr 1
  rw [List.map_append, List.prod_append, List.map_replicate]
  simp

theorem hasChartInputCover_reciprocalsCommonDenominator_factorial_of_equivInvariantPair (n0 : ℕ) (v : List ℚ) (m : ℕ) (v' : List ℚ) (he : EquivInvariantPair (m, v') (n0, v)) :
    HasChartInputCover.{u} v' (reciprocalsCommonDenominator v) (reciprocalsCommonDenominator v).factorial := by
  obtain ⟨kk, kk', -, hl⟩ := he
  have hl' : List.replicate kk (1 : ℚ) ++ v' = List.replicate kk' (1 : ℚ) ++ v := hl
  have hw : reciprocalsCommonDenominator v' = reciprocalsCommonDenominator v := by
    rw [← reciprocalsCommonDenominator_replicate_one_append kk v', hl', reciprocalsCommonDenominator_replicate_one_append]
  rw [← hw]
  exact @hasChartInputCover_reciprocalsCommonDenominator_factorial.{u} v'

end Foliation.AllRanks.Global.Stages

end
