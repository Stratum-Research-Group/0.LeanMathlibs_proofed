import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.UniformFrobeniusPowers
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceTheorems
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingExtension
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.TeichmullerBallCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupBallNormPower
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SupBallNormPowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.FrobeniusPowerSuprema
open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_frobenius_power_sup_eq (n : ℕ) (S : Type u) [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (h : S) (m : ℕ) (γ : Fin n → ℕ)
    (hγ1 : ∀ i ∈ C.xs, 1 ≤ γ i) (hγ0 : ∀ i ∉ C.xs, γ i = 0) :
    ∃ (s : ℕ) (c : Finset S), ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (τ : S →+* O) (jτ : S →+* WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ jτ →
      (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ γ i)) h) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ m)) ^ (p ^ s) =
        max (c.sup fun c' => V.v (τ c')) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ (m * p ^ s)) := by
  obtain ⟨s, c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.exists_frobenius_power_uniform (p := p) (n + n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ h) m
  obtain ⟨Q, d, hQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.exists_decomposition_pow C γ ((∑ i, C.α i) * (m * p ^ s)) c
  classical
  refine ⟨s, Q.support.image Q.coeff, fun O _ _ _ V hac τ jτ ht hj => ?_⟩
  have hBO : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPointOfChartDistLtOne V n S := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S
  obtain ⟨h0, h1, hpow⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial_ne_zero_and_v_lt_one_and_pow_le V C γ hγ1 hγ0 τ ht
  choose τ1 hk hb hsh using fun β : Fin n → O => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.exists_ballRing_hom_extending V C γ τ β h0 h1
  choose jτ1 hj1 using fun β : Fin n → O =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) (n + n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) (τ1 β)).exists
  have hr : V.v (∏ i, τ (C.coord i) ^ γ i) = V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial, map_prod, map_pow]
  set F : (Fin n → O) → ℝ≥0 := fun β => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (jτ1 β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ (C.equation p))) (jτ1 β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ h)) with hF
  have hsup : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall V C jτ (V.v (∏ i, τ (C.coord i) ^ γ i)) h = sSup (Set.range F) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.supNormOnBall
    congr 1
    ext x
    constructor
    · rintro ⟨j', τ₀', hL', -, hSC, hd, rfl⟩
      rw [hr] at hd
      obtain ⟨β, hβ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.of_ball_point V hac hBO ht hj h0 h1 hL' hSC hd
      obtain ⟨hspan, hcong⟩ := hβ (τ1 β) (jτ1 β) (hk β) (hb β) (hj1 β)
      refine ⟨β, ?_⟩
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V _ _ = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_sub_mem_span V (hcong h), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.untiltNorm_eq_of_span_eq V hspan]
    · rintro ⟨β, rfl⟩
      obtain ⟨hL, hD, hSC, hd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.point_in_ball V ht hj (hk β) (hb β) (hsh β) (hj1 β) h1
      exact ⟨(jτ1 β).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ), _, hL, hD, hSC, hr ▸ hd, rfl⟩
  have hG : ∀ β, max (F β) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ m) ^ p ^ s =
      max (V.v (MvPolynomial.eval β (MvPolynomial.map τ Q))) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ (m * p ^ s)) := by
    intro β
    have ht1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) (τ1 β) := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tiltUniformizer_shiftedChart (hk β)]; exact ht
    have e := hc O V (τ1 β) (jτ1 β) ht1 (hj1 β)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tiltUniformizer_shiftedChart (hk β)] at e
    rw [hF]
    simp only
    rw [e]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.max_v_eq_of_v_sub_le
    have hP : τ1 β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.polynomialToBallRing C γ Q) = MvPolynomial.eval β (MvPolynomial.map τ Q) := by
      have : (τ1 β).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.polynomialToBallRing C γ) = (MvPolynomial.eval β).comp (MvPolynomial.map τ) := by
        apply MvPolynomial.ringHom_ext
        · intro s'; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.polynomialToBallRing, hk]
        · intro i; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.polynomialToBallRing, hb]
      exact congrArg (fun f => f Q) this
    rw [hQ, map_add, hP, add_sub_cancel_left, map_mul, map_pow, hk, map_mul, map_pow]
    calc V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) ^ ((∑ i, C.α i) * (m * p ^ s)) * V.v (τ1 β d)
        ≤ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) ^ ((∑ i, C.α i) * (m * p ^ s)) :=
          mul_le_of_le_one_right zero_le (V.le_one _)
      _ = (V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) ^ (∑ i, C.α i)) ^ (m * p ^ s) := by rw [pow_mul]
      _ ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) ^ (m * p ^ s) := pow_le_pow_left₀ zero_le hpow _
  rw [hsup, Finset.sup_image]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.max_sSup_range_pow_eq_max F _ _ _ _ (p ^ s) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (fun β => (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.untiltNorm_le_of_mem_span V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_pair_one _ _)).trans (by rw [map_one])) hG
    (fun β => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.v_eval_le_of_forall_v_coeff_le V _ _ (fun I hI => ?_) β) (fun b hb => Finset.sup_le fun I _ => ?_)
    (by rw [← pow_mul])
  · rw [MvPolynomial.coeff_map]
    exact Finset.le_sup (f := (fun c' => V.v (τ c')) ∘ Q.coeff) (MvPolynomial.support_map_subset _ _ hI)
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.v_coeff_le_of_forall_v_eval_le V _ b hb I
    rwa [MvPolynomial.coeff_map] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.FrobeniusPowerSuprema
