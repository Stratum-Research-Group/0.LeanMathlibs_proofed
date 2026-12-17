import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.TeichmullerCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormalForm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {u ξ : WittVector p O} (hu : IsUnit u) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (u * ξ) := by
  obtain ⟨a, w, ha, hw, rfl⟩ := hξ
  obtain ⟨m, hm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.exists_eq_teichmuller_add_p_mul u
  have hu0 : IsUnit (u.coeff 0) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero u).1 hu
  have hw0 : IsUnit (w.coeff 0) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero w).1 hw
  refine ⟨u.coeff 0 * a, m * WittVector.teichmuller p a + u * w, ?_, ?_, ?_⟩
  · rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V hu0, one_mul]
    exact ha
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormalForm.isUnit_iff_isUnit_coeff_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltLocalRing.isUnit_iff_v_eq_one V]
    have hc : (m * WittVector.teichmuller p a + u * w).coeff 0
        = m.coeff 0 * a + u.coeff 0 * w.coeff 0 := by
      rw [← WittVector.constantCoeff_apply, map_add, map_mul, map_mul,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero]
    have h1 : V.v (u.coeff 0 * w.coeff 0) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V (hu0.mul hw0)
    have h2 : V.v (m.coeff 0 * a) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one _)) ha
    rw [hc, Valuation.map_add_eq_of_lt_right _ (h1 ▸ h2), h1]
  · have ht : WittVector.teichmuller p (u.coeff 0 * a)
        = WittVector.teichmuller p (u.coeff 0) * WittVector.teichmuller p a := map_mul _ _ _
    rw [ht]
    linear_combination (WittVector.teichmuller p a) * hm

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltNormMatchingUpward (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt V n S S' := by
  intro hAC C C' L T Tb δ h1 h2 τ' ht
  obtain ⟨j', hj', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' C' τ'
  obtain ⟨hL', hD'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' C' τ' j' ht hj'
  have hC' := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.corresponds_of_isTeichmullerLift V C' τ' j' ht hj').1
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V n n S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C C' L j' _ τ' hL' hD' hC'
  have hFFe : (j'.comp L.Φ) (C.equation p) = j' L.v * j' (C'.equation p) := by
    simp [RingHom.comp_apply, L.map_relation, map_mul]
  have hjv : IsUnit (j' L.v) := L.v_unit.map j'
  have hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((j'.comp L.Φ) (C.equation p)) := hFFe ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.isDistinguished_isUnit_mul V hjv hD'
  have hnorm : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) y = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) y := by
    intro y
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
    simp only [hFFe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePullsBackAlongLogLift.span_pair_mul_unit_right hjv]
  set τ₀ : Fin n → O := fun i => ∏ l, τ' (C'.coord l) ^ L.a i l with hτ₀
  have hxal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ'.comp L.Φ) = (∏ i, τ₀ i ^ C.α i) * ∏ i, τ' (L.u i) ^ C.α i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C.xs
    · simp only [RingHom.comp_apply, L.hx i hi, map_mul, map_prod, map_pow, mul_pow, hτ₀]
    · simp [C.α_zero i hi]
  have hvu : V.v (∏ i, τ' (L.u i) ^ C.α i) = 1 := by
    simp [map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V ((L.u_unit _).map τ')]
  have hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (j'.comp L.Φ) τ₀ := by
    refine ⟨fun i hi => ⟨j' (L.u i), (L.u_unit i).map j', ?_⟩, ?_, ?_⟩
    · simp only [RingHom.comp_apply, L.hx i hi, map_mul, map_prod, map_pow, hj'.2, hτ₀]
    · intro h0
      apply hC.1.1
      rw [hxal, h0, zero_mul]
    · have := hC.1.2
      rwa [hxal, map_mul, hvu, mul_one] at this
  have e1 := h1 (j'.comp L.Φ) τ₀ (τ'.comp L.Φ) hL hD hC
  have e2 := h2 j' _ hL' hD'
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V (j' (C'.equation p)) hD'
  have hmono : j' (∏ l, C'.coord l ^ δ l)
      = WittVector.teichmuller p (τ' (∏ l, C'.coord l ^ δ l)) := by
    simp only [map_prod, map_pow, hj'.2]
  have hnorm' : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (L.Φ (C.equation p))) y = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) y := hnorm
  simp only [RingHom.comp_apply] at e1
  simp only [hnorm'] at e1
  rw [← e1, e2, hmono, hN.1]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialTiltOfUntilt.UntiltNormMatchingUpward
