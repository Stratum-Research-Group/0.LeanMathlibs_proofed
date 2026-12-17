import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.NearnessOfLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.SpanMembershipOfNearness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceInBall
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartDistanceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsJacobianDeterminant {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Del : S') : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O)
    (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
    (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.JacobianNormEqMonomial (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (Del : S') (μ : Fin n → ℕ) : Prop :=
  ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' Del) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ μ l)) ∧
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ C'.α l)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (∏ l, C'.coord l ^ μ l)) ^ 2

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsBirationalModEquation {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') : Prop :=
  ∀ s' : S', ∃ (u : S') (s s₁ : S) (N M : ℕ) (w : S'),
    u * w - L.Φ (∏ l, C.coord l ^ C.α l) ^ M ∈ Ideal.span {C'.equation p} ∧
    L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u - L.Φ s₁ ∈ Ideal.span {C'.equation p} ∧
    L.Φ (∏ l, C.coord l ^ C.α l) ^ N * u * s' - L.Φ s ∈ Ideal.span {C'.equation p}

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChart_equation (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p = (p : S) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_eq_one_of_isUnit {x : O} (hx : IsUnit x) : V.v x = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h1 : V.v x * V.v y = 1 := by rw [← map_mul, hy, map_one]
  exact le_antisymm (V.le_one x) (by
    by_contra hlt
    have : V.v x * V.v y < 1 := lt_of_lt_of_le (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (not_le.1 hlt)
      (V.le_one y) (by positivity) one_pos) (by rw [mul_one])
    rw [h1] at this; exact lt_irrefl _ this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_tiltUniformizer_comp {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (τ : S' →+* O) :
    V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ.comp L.Φ)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ) := by
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ.comp L.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ * τ L.wπ := by
    have := congrArg τ L.hπ
    simpa [map_prod, map_pow, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer] using this
  rw [hx, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_eq_one_of_isUnit V (L.wπ_unit.map τ), mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChartDist_self (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C τ τ = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_zero_of_sub_mem_span {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j j' : S →+* WittVector p O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C.equation p)))
    (h : ∀ s, j' s - j s ∈ Ideal.span {j' (C.equation p)}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' = 0 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (by positivity)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_eq_zero_of_mem_span V hd (h _), zero_div]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O} {τ : S →+* O} {ξ : WittVector p O}
    (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    (h : ∀ l, j (C.coord l) - WittVector.teichmuller p (τ (C.coord l)) ∈ Ideal.span {ξ}) (μ : Fin n → ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ l, C.coord l ^ μ l)) = V.v (τ (∏ l, C.coord l ^ μ l)) := by
  obtain ⟨hT, -, -, -, -, -, hcongr, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ
  rw [map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_prod V hξ, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_pow V hξ, map_pow, map_pow, hcongr _ _ (h l), hT]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.corresponds_of_isTeichmullerLift {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} {jT : S →+* WittVector p O} (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (hτ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jT) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C jT τ := by
  obtain ⟨hL, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S C τ jT hτ hT
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation V n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C jT jT _ τ hL hD hτ hT).2 ⟨fun s => ?_, ?_⟩
  · simp
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_zero_of_sub_mem_span V hD (fun s => by simp)]; positivity

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} {jT : S →+* WittVector p O}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jT) (s : S) :
    WittVector.constantCoeff (jT s) = τ s := by
  rw [← hT.1]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S'} (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') {P : S' →+* WittVector p O}
    {τ' : Fin n → O}
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' P τ') : ∃ τ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (P.comp L.Φ) τ := by
  obtain ⟨τ, -, -, -, -, -, hτ, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_formalExpansionMaps_of_isLift V C C' L P τ' hP
  exact ⟨τ, hτ⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist (S : Type u) [CommRing S] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist V n S :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePreservesDist_of_correspondsIffInBall V n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistUltrametric V n S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift n S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondsIffInBall_of_untiltNormIsValuation V n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V))

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
