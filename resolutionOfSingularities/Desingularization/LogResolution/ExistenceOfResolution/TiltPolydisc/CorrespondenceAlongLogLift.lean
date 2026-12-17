import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftPullbackCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CorrespondenceChartIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
section
open NNReal
universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePullsBackAlongLogLift.span_pair_mul_unit_right {a b u : WittVector p O} (hu : IsUnit u) :
    Ideal.span ({a, u * b} : Set (WittVector p O)) = Ideal.span ({a, b} : Set (WittVector p O)) := by
  rw [Set.pair_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.span_pair_unit_mul hu, Set.pair_comm]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S]
    [CommRing S'] (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePullsBackAlongLogLift V n n' S S' := by
  intro _ C C' L j' τ₀' τ' _ hξ h
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ'.comp L.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ' * τ' L.wπ := by
    have := congrArg τ' L.hπ
    simpa [map_prod, map_pow, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer] using this
  have hτw : IsUnit (τ' L.wπ) := L.wπ_unit.map τ'
  have hval : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ'.comp L.Φ)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ') := by
    rw [hx, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V hτw, mul_one]
  have hFFe : (j'.comp L.Φ) (C.equation p) = j' L.v * j' (C'.equation p) := by
    simp [RingHom.comp_apply, L.map_relation, map_mul]
  have hjv : IsUnit (j' L.v) := L.v_unit.map j'
  have hspan : Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (τ'.comp L.Φ)),
      (j'.comp L.Φ) (C.equation p)} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ'), j' (C'.equation p)} :
        Set (WittVector p O)) := by
    rw [hFFe, hx, map_mul, mul_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.span_pair_unit_mul (hτw.map _), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePullsBackAlongLogLift.span_pair_mul_unit_right hjv]
  have hnorm : ∀ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ((j'.comp L.Φ) (C.equation p)) y = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) y := by
    intro y
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
    simp only [hFFe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePullsBackAlongLogLift.span_pair_mul_unit_right hjv]
  obtain ⟨⟨hne, hlt⟩, hi, hii⟩ := h
  have hU' := hU _ hξ
  have hr : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ') ≤ 1 := V.le_one _
  refine ⟨⟨?_, hval ▸ hlt⟩, ?_, ?_⟩
  · intro h0
    apply hne
    obtain ⟨w, hw⟩ := hτw.exists_right_inv
    have := congrArg (· * w) (hx.symm.trans h0)
    simpa [mul_assoc, hw] using this
  · intro i hi'
    rw [hnorm, hval]
    have key : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose V (j' (C'.equation p)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ'))
        ((∏ l, (j' (C'.coord l), WittVector.teichmuller p (τ' (C'.coord l))) ^ L.a i l) *
          (j' (L.u i), WittVector.teichmuller p (τ' (L.u i)))) := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_mul hU hξ hr
      · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_prod hU hξ hr
        intro l _
        by_cases hl : l ∈ C'.xs
        · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_pow hU hξ hr
          unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose
          rw [hU'.1]
          exact hi l hl
        · rw [L.a_zero i l hl, pow_zero]
          exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.isRelativelyClose_one hU hξ _
      · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose
        rw [hU'.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.v_eq_one_of_isUnit V ((L.u_unit i).map τ'), mul_one]
        exact (hU'.2.2.2.1 _ _).2 (hii (L.u i))
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RelativelyClose.IsRelativelyClose at key
    simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_prod, Prod.snd_prod, Prod.pow_fst,
      Prod.pow_snd] at key
    have e1 : (j'.comp L.Φ) (C.coord i) = (∏ l, j' (C'.coord l) ^ L.a i l) * j' (L.u i) := by
      rw [RingHom.comp_apply, L.hx i hi', map_mul, map_prod]; simp [map_pow]
    have e2 : WittVector.teichmuller p ((τ'.comp L.Φ) (C.coord i)) =
        (∏ l, WittVector.teichmuller p (τ' (C'.coord l)) ^ L.a i l) *
          WittVector.teichmuller p (τ' (L.u i)) := by
      rw [RingHom.comp_apply, L.hx i hi', map_mul, map_prod, map_mul, map_prod]; simp [map_pow]
    rw [← hU'.1 ((τ'.comp L.Φ) (C.coord i)), e1, e2]
    exact key
  · intro s
    rw [hspan]
    exact hii (L.Φ s)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
