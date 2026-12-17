import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.ChartDistanceOfMoveLift
section

open NNReal

universe u w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.isPointLift_moveLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (hN : 1 ≤ N)
    (j j' : SB →+* WittVector p O)
    (τ β : Fin nB → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ) (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j') : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j' τ := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N j τ hj
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
  obtain ⟨w, hw, he⟩ := hj.1 i hi
  refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) *
      ((W : WittVector p O) * WittVector.teichmuller p (β i))),
    hw.mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
  rw [hm.2 i, hW]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  rw [if_pos hi, he]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.untiltNorm_unit (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (i : Fin nB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (CB.logCoordOrOne i)) = if i ∈ CB.xs then V.v (τ i) else 1 := by
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hξ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  split_ifs with hi
  · obtain ⟨w, hw, he⟩ := hj.1 i hi
    rw [he, hmul, hTm, hunit w hw, mul_one]
  · rw [map_one, hunit 1 isUnit_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.chartDist_moveLift_le (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (j j' : SB →+* WittVector p O)
    (τ β : Fin nB → O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ) (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j') (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (CB.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j j' ≤ V.v (∏ i, τ i ^ CB.α i) ^ N := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.exists_units_map_prod_coord_pow_eq V CB N j τ hj
  obtain ⟨hTm, hmul, -, -, -, hle1, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  refine Finset.sup_le fun i _ => ?_
  rw [hm.2 i, add_sub_cancel_left, hW, hmul, hmul, hmul, hTm, hunit _ W.isUnit, mul_one, map_pow]
  set a := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (CB.equation p)) (j (CB.logCoordOrOne i))
  by_cases ha : a = 0
  · rw [ha, div_zero]; exact zero_le
  · rw [mul_assoc, mul_div_cancel_left₀ _ ha]
    exact mul_le_of_le_one_right zero_le (hle1 _)

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftIndependentOfLift.ChartDistanceOfMoveLift
