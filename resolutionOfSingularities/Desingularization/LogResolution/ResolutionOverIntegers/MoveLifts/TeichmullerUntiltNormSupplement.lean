import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNormSupplement
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.v_le_of_mem_span_singleton {x c : O} (h : x ∈ Ideal.span {c}) : V.v x ≤ V.v c := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [map_mul]
  exact mul_le_of_le_one_left zero_le (V.le_one d)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_lt_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O)
    (hx : V.v (WittVector.constantCoeff x) < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1 := by
  obtain ⟨hTm, hMul, hAdd, -, -, hLe1, -, -, -, -, hP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.exists_eq_teichmuller_constantCoeff_add_mul x
  rw [hy]
  refine lt_of_le_of_lt (hAdd _ _) (max_lt ?_ ?_)
  · rwa [hTm]
  · rw [hMul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hLe1 y)) hP

variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.exists_map_equation_eq_sub_teichmuller_mul (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) :
    ∃ W : WittVector p O, j (C.equation p) =
      (p : WittVector p O) - WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * W := by
  obtain ⟨W, -, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.exists_isUnit_prod_coord_pow_eq_teichmuller_mul hL
  exact ⟨W * j C.g, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast, hW, mul_assoc]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.constantCoeff_map_equation_mem_span (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) {c : O}
    (hc : V.v (∏ i, τ₀ i ^ C.α i) ≤ V.v c) :
    WittVector.constantCoeff (j (C.equation p)) ∈ Ideal.span {c} := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.exists_map_equation_eq_sub_teichmuller_mul V C j hL
  obtain ⟨e, he⟩ := V.dvd_of_le _ _ hc
  rw [hW, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, he]
  exact Ideal.sub_mem _ (Ideal.zero_mem _)
    (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self c)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.natCast_mem_span_teichmuller_map_equation (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) {c : O}
    (hc : V.v (∏ i, τ₀ i ^ C.α i) ≤ V.v c) :
    (p : WittVector p O) ∈
      Ideal.span ({WittVector.teichmuller p c, j (C.equation p)} : Set (WittVector p O)) := by
  obtain ⟨W, hW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.exists_map_equation_eq_sub_teichmuller_mul V C j hL
  obtain ⟨e, he⟩ := V.dvd_of_le _ _ hc
  have h : (p : WittVector p O) =
      (WittVector.teichmuller p e * W) * WittVector.teichmuller p c + 1 * j (C.equation p) := by
    rw [hW, he, map_mul]; ring
  rw [h]
  exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.untiltNorm_map_coord (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {i : Fin n} (hi : i ∈ C.xs) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord i)) = V.v (τ₀ i) := by
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  obtain ⟨hTm, hMul, -, -, -, -, -, -, -, hU, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  rw [he, hMul, hTm, hU w hw, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.ne_zero_of_mem_logCoords (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j : S →+* WittVector p O} {τ₀ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) {i : Fin n}
    (hi : i ∈ C.xs) : τ₀ i ≠ 0 := by
  intro h
  apply hL.2.1
  have hα := C.α_pos i hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, zero_pow (by omega)])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.v_prod_pow_exponent_eq_of_isAdmissible (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {τ₀ τ₀' ξ : Fin n → O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ₀ ξ) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ₀' ξ) :
    V.v (∏ i, τ₀' i ^ C.α i) = V.v (∏ i, τ₀ i ^ C.α i) := by
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, map_pow]
  by_cases hi : i ∈ C.xs
  · rw [← h i hi, ← h' i hi]
  · rw [C.α_zero i hi, pow_zero, pow_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions.exists_isUnit_map_coord_eq_and_sub_eq_mul (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {j j' : S →+* WittVector p O} {τ₀ τ₀' : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀)
    (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀') {i : Fin n} (hi : i ∈ C.xs) (hv : V.v (τ₀' i) = V.v (τ₀ i)) :
    ∃ w D : WittVector p O, IsUnit w ∧ j (C.coord i) = WittVector.teichmuller p (τ₀ i) * w ∧
      j' (C.coord i) - j (C.coord i) = WittVector.teichmuller p (τ₀ i) * D := by
  obtain ⟨w, hw, he⟩ := hL.1 i hi
  obtain ⟨w', -, he'⟩ := hL'.1 i hi
  obtain ⟨u, hu⟩ := V.dvd_of_le _ _ hv.le
  refine ⟨w, WittVector.teichmuller p u * w' - w, hw, he, ?_⟩
  rw [he, he', hu, map_mul]
  ring

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TeichmullerUntiltNormSupplement
