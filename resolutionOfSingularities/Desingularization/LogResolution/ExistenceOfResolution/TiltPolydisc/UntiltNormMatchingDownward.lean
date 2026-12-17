import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctorialitySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormMatchingDownward
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltNormMatchingDownward (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialUntiltOfTilt V n S S' := by
  classical
  intro hAC C C' L T Tb δ h1 h2 j' τ₀' hL hξ
  set ξ := j' (C'.equation p) with hξdef
  obtain ⟨hT, -, -, -, -, -, hcongr, -, -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC ξ hξ
  choose σ hσ using fun i => hsh (j' (C'.coord i))
  obtain ⟨τ', hτσ, hcorr, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists_of_untiltNormIsValuation V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S')
    hAC C' j' τ₀' σ hL hξ hσ
  obtain ⟨τ₀, hL0, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinateDisplacement.exists_isPointLift_comp_toRingHom V C C' L j' τ₀' hL
  have hξ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((j'.comp L.Φ) (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τ₀ hL0
  have hc0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V n n S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C C' L j' τ₀' τ' hL hξ hcorr
  have e1 := h1 (j'.comp L.Φ) τ₀ (τ'.comp L.Φ) hL0 hξ0 hc0
  have e2 := h2 τ' hcorr.1
  have hFFe : (j'.comp L.Φ) (C.equation p) = j' L.v * ξ := by
    simp [RingHom.comp_apply, L.map_relation, map_mul, hξdef]
  have hnorm : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) y = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := by
    intro y
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
    simp only [hFFe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePullsBackAlongLogLift.span_pair_mul_unit_right (L.v_unit.map j')]
  have hq : ∀ l, Ideal.Quotient.mk (Ideal.span {ξ}) (j' (C'.coord l)) =
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p (σ l)) :=
    fun l => Ideal.Quotient.eq.2 (hσ l)
  have hmem : j' (∏ l, C'.coord l ^ δ l) - WittVector.teichmuller p (∏ l, σ l ^ δ l) ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq]
    simp only [map_prod, map_pow, hq]
  have hmon : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j' (∏ l, C'.coord l ^ δ l)) = V.v (τ' (∏ l, C'.coord l ^ δ l)) := by
    rw [hcongr _ _ hmem, hT]
    simp only [map_prod, map_pow, hτσ]
  have hnorm' : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (L.Φ (C.equation p))) y = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := hnorm
  simp only [RingHom.comp_apply, hnorm'] at e1
  rw [e1, e2, hmon]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltNormMatchingDownward
