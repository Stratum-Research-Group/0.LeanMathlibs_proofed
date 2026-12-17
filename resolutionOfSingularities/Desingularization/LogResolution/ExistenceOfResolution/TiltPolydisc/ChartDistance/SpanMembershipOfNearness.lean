import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormZeroLocus
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.SpanMembershipOfNearness
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.sub_mem_span_of_isNear_of_chartDist_lt (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Del : S')
    (hDel : ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O)
      (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del)
    (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (Q₁ Q₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' Q₁ τ₁)
    (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' Q₂ τ₂)
    (hsp : Ideal.span {Q₂ (C'.equation p)} = Ideal.span {Q₁ (C'.equation p)})
    (ht : ∀ i, Q₁ (L.Φ (C.coord i)) - Q₂ (L.Φ (C.coord i)) ∈ Ideal.span {Q₁ (C'.equation p)})
    (hsc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V Q₁ Q₂) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' Q₁ Q₂ < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (Q₁ (C'.equation p)) (Q₁ Del)) :
    ∀ s', Q₁ s' - Q₂ s' ∈ Ideal.span {Q₁ (C'.equation p)} := by
  classical
  obtain ⟨τ, J, J', E, h, h', hτ, hJ, hJ', hE0, hEt, hEs, hh, hh', hsub, hu⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_formalExpansionMaps_of_isLift V C C' L Q₁ τ₁ h₁
  have hd₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (Q₁ (C'.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' Q₁ τ₁ h₁
  set ξ := Q₁ (C'.equation p) with hξ
  set m := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (Q₁ Del) with hm
  have hmpos : 0 < m := lt_of_le_of_lt (by positivity) hd
  have hjac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = Q₁ Del := hDel Q₁ τ₁ J' E h₁ hJ' hE0 hEt
  have hcc : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = Q₁ L.v * ξ := by
    rw [← hh, hJ.1, RingHom.comp_apply, L.map_relation, map_mul]
  have hJm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) = m := by
    rw [hcc, hjac, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul (L.v_unit.map Q₁))]
  have hI : Ideal.span {((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O]
      WittVector p O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h))} = Ideal.span {ξ} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom_apply, hcc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul (L.v_unit.map Q₁)]
  have hr0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V (fun _ : Fin n => (0 : O)) = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.ballRadius_eq_zero_of_forall V (fun _ => by simp)
  obtain ⟨ε', ψ', -, -, -, -, huniq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointTransport V n hAC _ _ h h' (J' L.v) E hτ.2.2 h₁.2.2
    hE0 hu hsub (fun _ => 0) _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isOpenUnitBallPoint_constantCoeffAlgHom V) (by rw [hJm, hr0]; positivity)
  rw [hJm, hI] at huniq
  have hc0 := huniq (fun _ => 0) _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isOpenUnitBallPoint_constantCoeffAlgHom V) (by rw [hr0]; exact hmpos)
    (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom_apply, ← hh', hJ'.1])
    (fun i => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeffAlgHom_apply, hE0 i, WittVector.teichmuller_zero, sub_zero]; exact Ideal.zero_mem _)
  obtain ⟨ε₂, ψ₂, hψ₂, hsp₂, hc₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S' hAC C' Q₁ Q₂ τ₁ τ₂ J' h₁ h₂ hJ' hsc
    (lt_of_lt_of_le hd (((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₁).2.2.2.2.2.1 _))
  rw [hsp] at hsp₂ hc₂
  have hrad₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε₂ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' Q₁ Q₂ := by
    obtain ⟨hl, hdv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S' C' Q₁ τ₁ J' ε₂ ψ₂ h₁ hJ' hψ₂
    rw [← hdv]
    refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_congr V _ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' _ τ₁ hl) (by rw [hsp, ← hsp₂]; rfl)
      (fun s => ?_)).symm
    have := hc₂ s
    rw [← hsp₂] at this
    exact this
  have hE₂ : ∀ i, ψ₂ (E i) ∈ Ideal.span {ξ} := by
    intro i
    have e1 : ψ₂ (J' (L.Φ (C.coord i))) = Q₁ (L.Φ (C.coord i)) + Q₁ (L.Φ (C.logCoordOrOne i)) * ψ₂ (E i) := by
      rw [hEt i, map_add, map_mul]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have h3 : Q₁ (L.Φ (C.logCoordOrOne i)) * ψ₂ (E i) =
        -((Q₁ (L.Φ (C.coord i)) - Q₂ (L.Φ (C.coord i))) +
          (Q₂ (L.Φ (C.coord i)) - ψ₂ (J' (L.Φ (C.coord i))))) := by
      rw [e1]; ring
    have hne := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_logFactor_ne_zero V hτ hd₁ i
    simp only [RingHom.comp_apply] at hne
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.mem_span_of_mul_mem_of_untiltNorm_ne_zero V hd₁ hne ?_
    rw [h3]
    exact (Ideal.neg_mem_iff _).2 (Ideal.add_mem _ (ht i) (hc₂ _))
  have hc2 := huniq ε₂ ψ₂ hψ₂ (by rw [hrad₂]; exact hd) (by rw [← hh', hsp₂])
    (fun i => by rw [WittVector.teichmuller_zero, sub_zero]; exact hE₂ i)
  have hz : ∀ k, V.v (ε₂ k) = 0 := by
    intro k
    have hm' : WittVector.teichmuller p (ε₂ k) ∈ Ideal.span {ξ} := by
      have := Ideal.sub_mem _ (hc2 k) (hc0 k)
      rwa [WittVector.teichmuller_zero, sub_sub_sub_cancel_right, sub_zero] at this
    obtain ⟨hT, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hd₁
    rw [← hT]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_eq_zero_of_mem_span V hd₁ hm'
  have hrz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε₂ = 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.ballRadius_eq_zero_of_forall V hz
  intro s'
  have hpc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius V hψ₂ hd₁ (J' s')
  rw [hrz, hJ'.1] at hpc
  have hm1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.mem_span_of_untiltNorm_eq_zero V hd₁ (le_antisymm hpc (by positivity))
  have e : Q₁ s' - Q₂ s' = -(ψ₂ (J' s') - Q₁ s') - (Q₂ s' - ψ₂ (J' s')) := by ring
  rw [e]
  exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 hm1) (hc₂ s')

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.SpanMembershipOfNearness
