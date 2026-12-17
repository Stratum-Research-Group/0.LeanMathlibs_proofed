import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupremumUntiltNormOnBallSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.exponent_eq_zero_of_not_mem {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ}
    (hχ : χ.IsStrictWithColours X L γ) : ∀ i ∉ χ.C.xs, γ i = 0 := by
  intro i hi
  have h1 := hχ.2.2.2.1 i
  rw [χ.C.α_zero i hi] at h1
  have hr : 1 ≤ X.r0 := le_trans (Nat.le_add_left 1 (2 * X.n)) X.r0_ge
  rcases Nat.mul_eq_zero.1 h1.symm with h | h
  · omega
  · exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_prod_and_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ) {j : χ.S →+* WittVector p O} {τ₀ : Fin χ.n → O}
    (hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j τ₀) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) = ∏ i, Vp.v (τ₀ i) ^ γ i ∧
      ∏ i, Vp.v (τ₀ i) ^ γ i < 1 := by
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.untiltNorm_prod_coord_pow_of_logCoords Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hd hl γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.exponent_eq_zero_of_not_mem hχ), ?_⟩
  have hr : 1 ≤ X.r0 := le_trans (Nat.le_add_left 1 (2 * X.n)) X.r0_ge
  have hπ := hl.2.2
  have e : Vp.v (∏ i, τ₀ i ^ χ.C.α i) = (∏ i, Vp.v (τ₀ i) ^ γ i) ^ X.r0 := by
    rw [map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, hχ.2.2.2.1 i, ← pow_mul, mul_comm]
  rw [e] at hπ
  by_contra hc
  exact absurd hπ (not_lt.2 (one_le_pow₀ (not_lt.1 hc)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_of_close (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p}
    {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (hχ : χ.IsStrictWithColours X L γ) {j j' : χ.S →+* WittVector p O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' (∏ l, χ.C.coord l ^ γ l)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)) ∧
    ∀ j₁ : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j₁ →
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j' j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j' j₁ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l))) ↔
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j₁ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ l, χ.C.coord l ^ γ l)))) := by
  obtain ⟨⟨τ, hl⟩, hdist⟩ := hj
  obtain ⟨⟨τ', hl'⟩, hdist'⟩ := hj'
  obtain ⟨hR, hR1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_prod_and_lt_one Vp hχ hl hdist
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1 := hd.trans (hR ▸ hR1)
  refine ⟨?_, fun j₁ hj₁ => ?_⟩
  · rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.radius_eq_prod_and_lt_one Vp hχ hl' hdist').1, hR]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ χ.C.xs
    · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius_eq_of_chartDist_lt_one Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hdist' hl hl' hd1 i
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius, if_pos hi] at h
      rw [h]
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.exponent_eq_zero_of_not_mem hχ i hi, pow_zero, pow_zero]
  · obtain ⟨⟨τ₁, hl₁⟩, _⟩ := hj₁
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall.hasSameCenter_chartDist_le_iff Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric Vp χ.n χ.S) hAC hl hl' hc hd.le (hR ▸ hR1) hl₁

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallRadius.RadiusOfCloseBalls
