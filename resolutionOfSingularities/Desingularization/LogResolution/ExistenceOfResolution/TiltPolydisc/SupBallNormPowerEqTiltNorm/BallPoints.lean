import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.TeichmullerBallCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdicLiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointExistence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallPoints
open scoped TensorProduct
section
universe u w

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.point_in_ball (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {γ : Fin n → ℕ} {τ : S →+* O} {β : Fin n → O}
    {τ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* O} {jτ : S →+* WittVector p O} {jτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* WittVector p O}
    (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) C τ jτ) (hk : ∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = τ s) (hb : ∀ i, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) = β i)
    (hsh : ∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ s) - τ s ∈ Ideal.span {τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)})
    (hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 jτ1) (h1 : V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) < 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ)) (fun i => τ (C.coord i)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ)) (C.equation p)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jτ (jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jτ (jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ)) ≤ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) := by
  have hsmall : ∀ i, V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) * β i) ≤ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) := fun i => by
    rw [map_mul]; exact mul_le_of_le_one_right zero_le (V.le_one _)
  have ht1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tiltUniformizer_shiftedChart hk]; exact ht
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ)) (C.equation p)) := by
    have h := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V (n + n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 jτ1 ht1 hj1).2
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_equation] at h
  refine ⟨⟨fun i hi => ⟨1 + WittVector.teichmuller p (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) * β i),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePower.isUnit_one_add_teichmuller V _ (lt_of_le_of_lt (hsmall i) h1), ?_⟩, ht.1, ht.2⟩, hD, ?_, ?_⟩
  · rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_shift_coord hk hb hj1 hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi, hj.2]
    ring
  · intro s
    rw [RingHom.comp_apply, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.constantCoeff_apply_of_comp hj1.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.constantCoeff_apply_of_comp hj.1]
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (hsh s)
    rw [← hd, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) h1
  · have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hD
    apply Finset.sup_le
    intro i _
    simp only [RingHom.comp_apply] at hN ⊢
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_shift_coord hk hb hj1 hj, add_sub_cancel_left, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_unit hj, hN.2.1, hN.1, hN.1]
    apply div_le_of_le_mul₀ zero_le zero_le
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hsmall i) zero_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.of_ball_point (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hBO : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPointOfChartDistLtOne V n S) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}
    {γ : Fin n → ℕ} {τ : S →+* O} {jτ : S →+* WittVector p O} (ht : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) C τ jτ)
    (h0 : τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) ≠ 0) (h1 : V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) < 1) {j' : S →+* WittVector p O} {τ₀' : Fin n → O}
    (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀') (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V jτ j') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jτ j' ≤ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ))) :
    ∃ β : Fin n → O, ∀ (τ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* O) (jτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* WittVector p O),
      (∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = τ s) →
      (∀ i, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) = β i) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 jτ1 →
      Ideal.span {jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ (C.equation p))} = Ideal.span {j' (C.equation p)} ∧
        ∀ s, j' s - jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ s) ∈ Ideal.span {j' (C.equation p)} := by
  obtain ⟨⟨J, hJ⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) n S C jτ
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jτ (fun i => τ (C.coord i)) := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S) C τ jτ ht hj).1
  obtain ⟨ε, ψ, hψ, hspan, hcong⟩ := hBO hac C jτ j' _ τ₀' J hL hL' hJ hSC (lt_of_le_of_lt hd h1)
  have hdV : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C jτ j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNorm.chartDist_eq_of_sub_mem_span_equation V C jτ j' (ψ.toRingHom.comp J) hspan hcong]
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballPointIsLiftAndChartDistEqRadius_of_isDistinguishedSubTeichmuller (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V)) C jτ _ J ε ψ hL hJ hψ).2
  have hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε ≤ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) := hdV ▸ hd
  have hε : ∀ i, V.v (ε i) ≤ V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) := fun i =>
    (Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)).trans hr
  choose β hβ using fun i => V.dvd_of_le (ε i) (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) (hε i)
  refine ⟨β, fun τ1 jτ1 hk hb hj1 => ?_⟩
  have hsub := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_shift_sub hk hj1 hj
  have hpsi : ∀ s, ψ (J s) - jτ s ∈ Ideal.span {WittVector.teichmuller p (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ))} := by
    intro s
    have hf : MvPowerSeries.constantCoeff (J s - algebraMap (WittVector p O)
        (MvPowerSeries (Fin n) (WittVector p O)) (jτ s)) = 0 := by
      rw [map_sub, hJ.1 s, ← MvPowerSeries.c_eq_algebraMap]
      simp
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint V _ hf ε ψ hψ _ hε
    rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h
  have heq : ψ.toRingHom.comp J = jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ) := by
    obtain ⟨_, _, huniq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUnique_lift_of_isAdicComplete n S C (WittVector p O)
      (Ideal.span {WittVector.teichmuller p (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ))}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V _ h0 h1)
      ((jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ)).comp C.τ) ((Ideal.Quotient.mk _).comp jτ) (by
        refine RingHom.ext fun r => ?_
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub]
        exact hsub _)
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨rfl, ?_⟩).symm
    · apply MvPolynomial.ringHom_ext
      · intro z; simp
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [show C.τ (MvPolynomial.X i) = C.coord i from rfl]
        have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C jτ J hJ ψ hψ i
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [e1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_shift_coord hk hb hj1 hj, hβ i]
    · ext s
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Ideal.Quotient.eq]
      exact hpsi s
    · ext s
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [Ideal.Quotient.eq]
      exact hsub s
  have e : ∀ s, jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ s) = ψ (J s) := fun s => (congrArg (fun f => f s) heq).symm
  refine ⟨?_, fun s => ?_⟩
  · rw [e]; exact hspan
  · rw [e]; exact hcong s

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallPoints
