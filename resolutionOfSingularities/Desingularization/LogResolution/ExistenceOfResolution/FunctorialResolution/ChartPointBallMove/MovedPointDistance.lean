import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.ColorsUnderBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.BallPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.PrincipalIdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.MovedCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.MovedPointDistance
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.lift_monomial_eq_teichmuller_mul_unit (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) :
    ∃ w : WittVector p O, IsUnit w ∧
      j (∏ i, C.coord i ^ C.α i) = WittVector.teichmuller p (∏ i, τ₀ i ^ C.α i) * w := by
  classical
  have h : ∀ i, ∃ w : WittVector p O, IsUnit w ∧
      j (C.coord i ^ C.α i) = WittVector.teichmuller p (τ₀ i ^ C.α i) * w := by
    intro i
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, he⟩ := hL.1 i hi
      exact ⟨w ^ C.α i, hw.pow _, by rw [map_pow, he, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by rw [C.α_zero i hi, pow_zero, pow_zero, map_one, map_one, one_mul]⟩
  choose w hw he using h
  refine ⟨∏ i, w i, Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one (fun i _ => hw i), ?_⟩
  rw [map_prod, map_prod (WittVector.teichmuller p : O →* WittVector p O), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => he i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_monomial_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (j (∏ i, C.coord i ^ C.α i)) = Vp.v (∏ i, τ₀ i ^ C.α i) := by
  obtain ⟨w, hw, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.lift_monomial_eq_teichmuller_mul_unit Vp C j τ₀ hL
  rw [he]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hξ _ hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_pow (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (x ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ^ k := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact hunit 1 isUnit_one
  | succ k ih => rw [pow_succ, pow_succ, hmul, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_neg (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := by
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [← neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_sub_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (x - y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ y) := by
  obtain ⟨-, -, hadd, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [sub_eq_add_neg, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_neg Vp hξ y]
  exact hadd _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_mul_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (a x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ (a * x) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x := by
  obtain ⟨-, hmul, -, -, -, hle, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
  rw [hmul]
  exact mul_le_of_le_one_left zero_le (hle a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_parameter_eq (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (hχs : χ.IsStrictForRootedSetup Er) {Tl : χ.S}
    (hTl : χ.IsLiftOfSection Er.boundaryFunction Tl) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : χ.S →+* WittVector p O) (τ₀ : Fin χ.n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j τ₀) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) = Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.functionNorm_eq_untiltNorm_of_lift Vp χ j hTl
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.functionNorm_eq_untiltIdealNorm_span Vp χ j Er.boundaryFunction
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.untiltIdealNorm_of_strict Vp χ j Er.boundaryIdeal hχs.1
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_monomial_eq Vp χ.C j τ₀ hL hd, ← h1]
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j Er.boundaryFunction : ℝ) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (∏ i, χ.C.coord i ^ χ.C.α i)) : ℝ) := by
    rw [h2]; exact h3
  exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_parameter_le (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (hχs : χ.IsStrictForRootedSetup Er) {Tl : χ.S}
    (hTl : χ.IsLiftOfSection Er.boundaryFunction Tl) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j j' : χ.S →+* WittVector p O) (τ₀ : Fin χ.n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j τ₀) (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C j' τ₀) (hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (χ.C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j Tl) ≤ Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
  obtain ⟨-, -, -, -, -, -, hcong, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd'
  have hm : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) Tl ∈
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _) := by
    rw [← hχs.1]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.lift_mem_globalIdealOfSpec χ Er.boundaryFunction hTl
  rw [SetLike.mem_coe, Ideal.mem_span_singleton'] at hm
  obtain ⟨a, ha⟩ := hm
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq] at ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 ha
  have hTl' : Tl = a0 * (∏ i, χ.C.coord i ^ χ.C.α i) - b * χ.C.equation p := by rw [hb]; ring
  have hxα' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_monomial_eq Vp χ.C j' τ₀ hL' hd'
  have hxα := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_monomial_eq Vp χ.C j τ₀ hL hd'
  have hFF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j (χ.C.equation p)) ≤ Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    have e : j (χ.C.equation p) - (j' (∏ i, χ.C.coord i ^ χ.C.α i) * j' χ.C.g - j (∏ i, χ.C.coord i ^ χ.C.α i) * j χ.C.g) ∈
        Ideal.span {j' (χ.C.equation p)} := by
      refine Ideal.mem_span_singleton'.2 ⟨1, ?_⟩
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast]; ring
    rw [hcong _ _ e]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_sub_le Vp hd' _ _).trans (max_le ?_ ?_)
    · rw [mul_comm]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_mul_le Vp hd' _ _).trans hxα'.le
    · rw [mul_comm]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_mul_le Vp hd' _ _).trans hxα.le
  rw [hTl', map_sub, map_mul, map_mul]
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_sub_le Vp hd' _ _).trans (max_le ?_ ?_)
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_mul_le Vp hd' _ _).trans hxα.le
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_mul_le Vp hd' _ _).trans hFF

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.moved_chart_point_distance (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) (hχs : χ.IsStrictForRootedSetup Er) {Tl : χ.S}
    (hTl : χ.IsLiftOfSection Er.boundaryFunction Tl) (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : χ.S →+* WittVector p O)
    (Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg) (N : ℕ)
    (ε : Fin χ.n → O) (ψ : MvPowerSeries (Fin χ.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) ∧
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) : ℝ) < (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) : ℝ) ^ N := by
  obtain ⟨⟨τ₀, hL⟩, hd⟩ := hj
  have hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp χ.C (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) τ₀ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.is_lift_of_moved_point Vp χ.C j τ₀ hL Jg hG _ ε ψ hψ
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ((ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) (χ.C.equation p)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished Vp χ.n χ.S χ.C _ τ₀ hL'
  refine ⟨⟨⟨τ₀, hL'⟩, hd'⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointTranslation.hasSameCenter_ball_point Vp j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))
    (fun s => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval, hG.1]) ψ hψ, ?_⟩
  obtain ⟨htm, hmul, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp _ hd'
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_parameter_eq Er χ hχs hTl Vp j τ₀ hL hd
  have hQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_parameter_le Er χ hχs hTl Vp j _ τ₀ hL hL' hd'
  have hc0 : 0 < Vp.v (∏ i, τ₀ i ^ χ.C.α i) := by
    rcases eq_or_lt_of_le (zero_le' : (0 : ℝ≥0) ≤ Vp.v (∏ i, τ₀ i ^ χ.C.α i)) with h | h
    · exact absurd (Vp.eq_zero _ h.symm) hL.2.1
    · exact h
  have hterm : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ((ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) (χ.C.equation p))
      ((ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) (χ.C.coord i) - j (χ.C.coord i)) /
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ((ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) (χ.C.equation p)) (j (χ.C.logCoordOrOne i)) <
      Vp.v (∏ i, τ₀ i ^ χ.C.α i) ^ N := by
    intro i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.moved_coordinate_eq χ.C j Jg hG _ Vp ε ψ hψ i, add_sub_cancel_left, hmul, hmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.uNorm_pow Vp hd', htm]
    have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ((ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) (χ.C.equation p)) (j Tl) ^ N * Vp.v (ε i) <
        Vp.v (∏ i, τ₀ i ^ χ.C.α i) ^ N := by
      calc _ ≤ Vp.v (∏ i, τ₀ i ^ χ.C.α i) ^ N * Vp.v (ε i) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hQ N) zero_le
        _ < Vp.v (∏ i, τ₀ i ^ χ.C.α i) ^ N * 1 := mul_lt_mul_of_pos_left (hψ.1 i) (pow_pos hc0 N)
        _ = _ := mul_one _
    rcases eq_or_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ((ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) (χ.C.equation p)) (j (χ.C.logCoordOrOne i))) 0 with ha | ha
    · rw [ha, div_zero]; exact pow_pos hc0 N
    · rw [mul_div_cancel_left₀ _ ha]; exact hb
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j (ψ.toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg (j Tl ^ N))) < Vp.v (∏ i, τ₀ i ^ χ.C.α i) ^ N := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
    exact (Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by rw [_root_.bot_eq_zero]; exact (pow_pos hc0 N).ne'))).2
      fun i _ => hterm i
  rw [hP]
  exact_mod_cast hlt

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointBallMove.MovedPointDistance
