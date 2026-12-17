import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingExtension
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.TeichmullerBallCoordinates
open scoped TensorProduct
section
universe u w

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_coordMonomial {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} {jτ : S →+* WittVector p O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) C τ jτ) (γ : Fin n → ℕ) :
    jτ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) = WittVector.teichmuller p (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial, map_prod, map_pow, hj.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_unit {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {τ : S →+* O} {jτ : S →+* WittVector p O}
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) C τ jτ) (i : Fin n) :
    jτ (C.logCoordOrOne i) = WittVector.teichmuller p (τ (C.logCoordOrOne i)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne
  split_ifs
  · exact hj.2 i
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.constantCoeff_apply_of_comp {τ : S →+* O} {j : S →+* WittVector p O}
    (h : WittVector.constantCoeff.comp j = τ) (s : S) :
    WittVector.constantCoeff (j s) = τ s := congrArg (fun f => f s) h

variable {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {γ : Fin n → ℕ} {τ : S →+* O} {β : Fin n → O} {τ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_chartRingToBallRing {jτ : S →+* WittVector p O} {jτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* WittVector p O}
    (hk : ∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = τ s) (hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 jτ1)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) C τ jτ) : jτ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ) = jτ := by
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S C τ).unique ⟨?_, fun i => ?_⟩ hj
  · ext s
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.constantCoeff_apply_of_comp hj1.1, hk]
  · simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_castAdd C γ i, hj1.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_castAdd, hk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_ballCoord {jτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* WittVector p O} (hb : ∀ i, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) = β i)
    (hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 jτ1) (i : Fin n) :
    jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) = WittVector.teichmuller p (β i) := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_natAdd C γ i, hj1.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_natAdd, hb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_shift_coord {jτ : S →+* WittVector p O} {jτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* WittVector p O}
    (hk : ∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = τ s) (hb : ∀ i, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) = β i)
    (hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 jτ1) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) C τ jτ) (i : Fin n) :
    jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ (C.coord i)) = jτ (C.coord i) + jτ (C.logCoordOrOne i) * WittVector.teichmuller p (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) * β i) := by
  have hK := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_chartRingToBallRing hk hj1 hj
  have e : ∀ s, jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = jτ s := fun s => congrArg (fun f => f s) hK
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift_coord, map_add, map_mul, e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_ballCoord hb hj1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_coordMonomial hj]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_shift_sub {jτ : S →+* WittVector p O} {jτ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* WittVector p O}
    (hk : ∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = τ s) (hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 jτ1)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift (p := p) C τ jτ) (s : S) :
    jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ s) - jτ s ∈ Ideal.span {WittVector.teichmuller p (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ))} := by
  have hK := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_chartRingToBallRing hk hj1 hj
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift_sub_chartRingToBallRing_mem C γ s)
  have e : jτ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ s) - jτ s = jτ1 d * WittVector.teichmuller p (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) := by
    rw [← congrArg (fun f => f s) hK, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.teichmuller_coordMonomial hj, ← congrArg (fun f => f (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) hK]
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [← map_sub, ← hd, map_mul]
  rw [e]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tiltUniformizer_shiftedChart (hk : ∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = τ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) τ1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.prod_shiftedChart_coord_pow_exponent C γ (τ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →* O)
  simp only [MonoidHom.coe_coe] at h
  rw [h]
  simp only [hk]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.TeichmullerBallCoordinates
