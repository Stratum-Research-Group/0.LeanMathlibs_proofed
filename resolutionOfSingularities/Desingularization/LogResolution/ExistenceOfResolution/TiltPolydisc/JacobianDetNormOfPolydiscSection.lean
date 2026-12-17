import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.UntiltNormRescaling
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianDeterminantRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasicSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftOfQuotientSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianDetNormOfPolydiscSection
section
open MvPowerSeries
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.jacobianDetNormLowerBound_of_polydiscSection (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S']
    (hσ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsRescaledPowerSeriesSection V n S S') : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundOnPolydisc V n S S' := by
  classical
  intro hAC C C' L Del T γ I δ f₀ hδ hK h1 h2 h3 hDel h5 h6 j' τ' hL hD
  obtain ⟨⟨J', hJ'⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) n S' C' j'
  obtain ⟨⟨J, hJ⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUniquePowerSeriesExtension (p := p) (O := O) n S C (j'.comp L.Φ)
  obtain ⟨⟨τ, hLj, -⟩, E, hE0, hErel, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.logLiftFunctoriality V n n S S' C C' L j' τ' J' J hL hJ' hJ
  obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.equationEqDistinguishedPowerSeries (n := n) (S := S) V C (j'.comp L.Φ) τ J hLj hJ
  have hπ : V.v (∏ i, τ i ^ C.α i) < 1 := hLj.2.2
  have hdet : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' Del := hDel j' τ' J' E hL hJ' hE0 hErel
  have hcc : constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = j' L.v * j' (C'.equation p) := by
    rw [← hh, hJ.1, RingHom.comp_apply, L.map_relation, map_mul]
  have hspan : Ideal.span {constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} = Ideal.span {j' (C'.equation p)} := by
    rw [hcc]; exact Ideal.span_singleton_mul_left_unit (L.v_unit.map j') _
  by_cases hr0 : I.Nonempty ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) = 0
  · obtain ⟨⟨i, hi⟩, h0⟩ := hr0
    rw [h0, zero_pow (Finset.card_ne_zero.2 ⟨i, hi⟩)]; exact bot_le
  have hr1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) ≤ 1 :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD).2.2.2.2.2.1 _
  have hρex : ∀ i, ∃ c : O, c ≠ 0 ∧
      V.v c = if i ∈ I then _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) else 1 := by
    intro i
    split_ifs with hi
    · have hrpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l))) := by
        rcases eq_or_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (L.Φ (∏ l, C.coord l ^ γ l)))) 0 with h0 | h0
        · exact absurd ⟨⟨i, hi⟩, h0⟩ hr0
        · exact pos_iff_ne_zero.2 h0
      obtain ⟨c, hc⟩ := V.exists_val _ hrpos hr1
      refine ⟨c, fun hc0 => ?_, hc⟩
      rw [hc0, map_zero] at hc
      exact hrpos.ne hc
    · exact ⟨1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.one_ne_zero_of_perfectCompleteValuation V, map_one _⟩
  choose ρ hρ0 hρv using hρex
  obtain ⟨σ, hσΦ, hσFF, hσcc, hσball⟩ := hσ hAC C C' L Del T γ I δ f₀ hδ hK h1 h2 h3 hDel h5 h6 j' τ' hL hD
    J (∏ i, τ i ^ C.α i) h ρ hJ hh hπ hρ0 hρv
  obtain ⟨Θ, hΘ0, hΘ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsPowerSeriesLiftOfQuotientMap V n n S' C' j' τ' J' (∏ i, τ i ^ C.α i) ρ h σ hπ hL hJ' hspan.symm hσFF
    hσcc hσball
  have ha : HasSubst Θ := hasSubst_of_constantCoeff_zero hΘ0
  have hrel : ∀ i, subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i ∈
      Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} := by
    intro i
    have eL : substAlgHom ha (J' (L.Φ (C.coord i))) =
        algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * subst Θ (E i) := by
      rw [hErel i, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, coe_substAlgHom ha]
    have eR : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (J (C.coord i)) =
        algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) ((j'.comp L.Φ) (C.coord i)) +
        algebraMap (WittVector p O) _ ((j'.comp L.Φ) (C.logCoordOrOne i)) *
          (algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i) := by
      rw [hJ.2 i, map_add, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.rescaleTeichmuller_X]
    have e1 := hΘ (L.Φ (C.coord i))
    rw [hσΦ, ← coe_substAlgHom ha, eL, eR] at e1
    have e2 : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (j' (L.Φ (C.logCoordOrOne i))) *
        (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i) ∈
        Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} := by
      have := Ideal.Quotient.eq.1 e1
      convert this using 1
      simp only [RingHom.comp_apply]
      ring
    by_cases hi : i ∈ C.xs
    · obtain ⟨w, hw, hjw⟩ := hLj.1 i hi
      have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν] at e2
      change algebraMap (WittVector p O) _ ((j'.comp L.Φ) (C.coord i)) * _ ∈ _ at e2
      rw [hjw] at e2
      have e3 := Ideal.mul_mem_left _
        (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
          (↑hw.unit⁻¹ : WittVector p O)) e2
      have hw' : algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
            (↑hw.unit⁻¹ : WittVector p O) *
          (algebraMap (WittVector p O) _ (WittVector.teichmuller p (τ i) * w) *
            (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i)) =
          algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
            (WittVector.teichmuller p (τ i)) *
          (subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i) := by
        rw [← mul_assoc, ← map_mul, mul_comm (WittVector.teichmuller p (τ i)) w, ← mul_assoc,
          IsUnit.val_inv_mul, one_mul]
      rw [hw'] at e3
      have e4 := e3
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries] at e4
      have hαi : C.α i ≠ 0 := by have := C.α_pos i hi; omega
      have hτ0 : τ i ≠ 0 := fun h0 => hLj.2.1 (Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [h0, zero_pow hαi]))
      have hle : V.v (∏ l, τ l ^ C.α l) ≤ V.v (τ i) := by
        have hd1 : τ i ∣ τ i ^ C.α i := dvd_pow_self (τ i) hαi
        have hd2 : τ i ^ C.α i ∣ ∏ l, τ l ^ C.α l :=
          Finset.dvd_prod_of_mem (fun l => τ l ^ C.α l) (Finset.mem_univ i)
        obtain ⟨c, hc⟩ := hd1.trans hd2
        rw [hc, map_mul]
        exact mul_le_of_le_one_right bot_le (V.le_one c)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.TeichmullerRescaling.rescaleTeichmuller_distinguishedPowerSeries]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.gaussQuotTeichmullerTorsionFree V n _ (τ i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ h) _ hπ hτ0 hle e4
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      simpa only [hν, map_one, one_mul] using e2
  have hJB := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.prodRadiusLeNormJacDet V n (∏ i, τ i ^ C.α i) ρ h E Θ hπ hE0 hΘ0 hrel
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormRescaling.untiltNorm_congr_span V hspan, hdet] at hJB
  simp_rw [hρv] at hJB
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const] at hJB
  exact hJB

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianDetNormOfPolydiscSection
