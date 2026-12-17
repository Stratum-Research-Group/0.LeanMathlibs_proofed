import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.FunctionNormsUnderMoves
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.lift_coordinate_ne_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ₀ : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) {k : Fin n} (hk : k ∈ C.xs) : τ₀ k ≠ 0 := by
  intro h0
  apply hL.2.1
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  rw [h0, zero_pow (by have := C.α_pos k hk; omega)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_under_small_move (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j j' : χ.S →+* WittVector p O)
    (f : Γ(V, ⊤)) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ j f) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') (N : ℕ)
    (hN : 1 ≤ N) (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) ≤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f ^ N : NNReal) : ℝ)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j' f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f := by
  obtain ⟨⟨τ, hL⟩, hD⟩ := hP
  obtain ⟨⟨τ', hL'⟩, hD'⟩ := hP'
  obtain ⟨Tl, hTl, k, hk, r, v, hv, he⟩ := hA
  have hf := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_adapted Vp χ j hD f hL hk hv hTl he
  rw [hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.functionNorm_eq_of_adapted Vp χ j' hD' f hL' hk hv hTl he]
  rw [hf] at hd
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  congr 1
  obtain ⟨w, hw, hjt⟩ := hL.1 k hk
  obtain ⟨w', hw', hjt'⟩ := hL'.1 k hk
  rcases (Vp.le_one (τ k)).lt_or_eq with hlt | heq
  · have hpos : 0 < Vp.v (τ k) := pos_iff_ne_zero.mpr (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.lift_coordinate_ne_zero Vp hL hk (Vp.eq_zero _ h))
    have hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := by
      have h1 : (Vp.v (τ k) ^ r) ^ N < 1 :=
        pow_lt_one₀ (by positivity) (pow_lt_one₀ (by positivity) hlt hr.ne') (by omega)
      have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' : ℝ) < 1 := lt_of_le_of_lt hd (by exact_mod_cast h1)
      exact_mod_cast this
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' (χ.C.coord k) - j (χ.C.coord k)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j (χ.C.logCoordOrOne k)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' :=
      Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' (χ.C.coord i) - j (χ.C.coord i)) /
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j (χ.C.logCoordOrOne i))) (Finset.mem_univ k)
    have hν : χ.C.logCoordOrOne k = χ.C.coord k := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hk]
    rw [hν, hjt, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw] at hle
    have h5 := (div_lt_one hpos).mp (lt_of_le_of_lt hle hdlt)
    have hlt3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' (χ.C.coord k) - WittVector.teichmuller p (τ k) * w) <
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (WittVector.teichmuller p (τ k) * w) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw]; exact h5
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_eq_of_sub_lt Vp hD' hlt3
    rw [hjt', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw] at this
    exact this
  · have hc := hS (χ.C.coord k)
    rw [map_sub, hjt, hjt', map_mul, map_mul] at hc
    simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at hc
    have hwu : IsUnit (w.coeff 0) := by simpa using hw.map WittVector.constantCoeff
    have hwu' : IsUnit (w'.coeff 0) := by simpa using hw'.map WittVector.constantCoeff
    have hu : Vp.v (τ k * w.coeff 0) = 1 := by
      rw [map_mul, heq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.valuation_unit_eq_one Vp hwu, one_mul]
    have hx := Valuation.map_eq_of_sub_lt Vp.v (hc.trans_eq hu.symm)
    rw [hu, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.valuation_unit_eq_one Vp hwu', mul_one] at hx
    rw [hx, heq]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.FunctionNormsUnderMoves
