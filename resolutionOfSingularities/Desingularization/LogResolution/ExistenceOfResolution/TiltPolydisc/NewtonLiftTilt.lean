import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormZeroLocus
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonApproximationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonLiftTilt
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerConstantCoeff.constantCoeff_eq_of_sub_mem_span_p {x y : WittVector p O} (h : x - y ∈ Ideal.span {((p : ℕ) : WittVector p O)}) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h
  have hc := congrArg WittVector.constantCoeff hw
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, map_sub] at hc
  exact sub_eq_zero.1 hc.symm

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsNewtonLiftTilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S S' : Type u) [CommRing S] [CommRing S'] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltNewtonApproximation V n S S' := by
  classical
  intro hAC C C' Lb Del hDel σ₁' hσ₁ τ hτ hsc hd
  have hdN : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (σ₁'.comp Lb.Φ) τ < V.v (σ₁' Del) ^ 2 := by exact_mod_cast hd
  obtain ⟨P₁, hP₁, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') σ₁'
  obtain ⟨hl₁, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') σ₁' P₁ hσ₁ hP₁
  obtain ⟨jT, hjT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) τ
  obtain ⟨hlT, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) τ jT hτ hjT
  obtain ⟨τ0, J, J', E, h, h', hτ0, hJ, hJ', hE0, hEt, hEs, hh, hh', hsub, hu⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_formalExpansionMaps_of_isLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lb P₁ _ hl₁
  have hpd := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isDistinguished_p V
  have hjac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = P₁ Del := hDel P₁ _ J' E hl₁ hJ' hE0 hEt
  set m := V.v (σ₁' Del) with hm
  have hm1 : m ≤ 1 := V.le_one _
  have hm21 : m ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hm1
  have hmpos : 0 < m := by
    by_contra h0
    have hz : m = 0 := le_antisymm (not_lt.1 h0) (by positivity)
    rw [hz] at hdN; simp at hdN
  have hP₁p : P₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p) = (p : WittVector p O) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChart_equation, map_natCast]
  have hjTp : jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).equation p) = (p : WittVector p O) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChart_equation, map_natCast]
  have hcc : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ0 i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).α i) h)
      = P₁ Lb.v * (p : WittVector p O) := by
    rw [← hh, hJ.1, RingHom.comp_apply, Lb.map_relation, map_mul, hP₁p]
  have hJm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ0 i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).α i) h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) = m := by
    rw [hcc, hjac, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_congr V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul (Lb.v_unit.map P₁)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hP₁]
  have hdVB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (P₁.comp Lb.Φ) jT = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (σ₁'.comp Lb.Φ) τ := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_tiltChartDist_of_cofactor_eq_zero V rfl, ← RingHom.comp_assoc, hP₁.1, hjT.1]
  have hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (P₁.comp Lb.Φ) jT := by
    intro s
    rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hjT, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hP₁]
    exact hsc s
  obtain ⟨ε, ψ, hψ, hspψ, hψc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S hAC (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (P₁.comp Lb.Φ) jT τ0 _ J
    hτ0 hlT hJ hSC (by rw [hdVB]; exact lt_of_lt_of_le hdN hm21)
  rw [hjTp] at hspψ hψc
  have hI : Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ0 i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).α i) h)}
      = Ideal.span {(p : WittVector p O)} := by
    rw [← hh, hspψ]
  have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (σ₁'.comp Lb.Φ) τ := by
    obtain ⟨hl, hdv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (P₁.comp Lb.Φ) τ0 J ε ψ hτ0 hJ hψ
    rw [← hdv, ← hdVB]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_congr V _ _ _ (by rw [hjTp]; exact hpd)
      (by rw [hjTp]; exact hspψ) (fun s => ?_)
    have hn := (Ideal.neg_mem_iff _).2 (hψc s)
    rw [neg_sub] at hn; rw [hjTp]; exact hn
  have hrad2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ0 i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).α i) h))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ^ 2 := by
    rw [hJm, hrad]; exact hdN
  obtain ⟨ε', ψ', hψ', hrad', hsp', hE', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointTransport V n hAC _ _ h h' (J' Lb.v) E hτ0.2.2 hl₁.2.2
    hE0 hu hsub ε ψ hψ hrad2
  rw [hJm] at hrad'
  have hE'' : ∀ i, ψ' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {(p : WittVector p O)} :=
    fun i => hI ▸ hE' i
  have hrε : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < 1 := by rw [hrad]; exact lt_of_lt_of_le hdN hm21
  have hrε' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' < 1 := by
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' * m < m * m := by
      calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' * m ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := hrad'
        _ < m ^ 2 := by rw [hrad]; exact hdN
        _ = m * m := sq m
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right h1 (by positivity)) hm1
  set Q' : S' →+* WittVector p O := ψ'.toRingHom.comp J' with hQdef
  have hQ'apply : ∀ s', Q' s' = ψ' (J' s') := fun _ => rfl
  have ht : ∀ i, (Q'.comp Lb.Φ) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i) - jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i)
      ∈ Ideal.span {(p : WittVector p O)} := by
    intro i
    have e1 : (Q'.comp Lb.Φ) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i) =
        P₁ (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i)) + P₁ (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).logCoordOrOne i)) * ψ' (E i) := by
      rw [RingHom.comp_apply, hQ'apply, hEt i, map_add, map_mul]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have e2 : ψ (J ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i)) =
        P₁ (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i)) + P₁ (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).logCoordOrOne i)) * WittVector.teichmuller p (ε i) := by
      rw [hJ.2 i, map_add, map_mul, hψ.2 i]
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, RingHom.comp_apply]
    have h3 : (Q'.comp Lb.Φ) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i) - jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i) =
        P₁ (Lb.Φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).logCoordOrOne i)) * (ψ' (E i) - WittVector.teichmuller p (ε i)) -
          (jT ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i) - ψ (J ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i))) := by
      rw [e1, e2]; ring
    rw [h3]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hE'' i)) (hψc _)
  have hs : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (p : WittVector p O) ((Q'.comp Lb.Φ) s - jT s) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε) := by
    intro s
    have e : (Q'.comp Lb.Φ) s - jT s =
        (ψ' (J' (Lb.Φ s)) - MvPowerSeries.constantCoeff (J' (Lb.Φ s))) -
        ((ψ (J s) - MvPowerSeries.constantCoeff (J s)) + (jT s - ψ (J s))) := by
      rw [hJ'.1, hJ.1]; simp only [RingHom.comp_apply]; rw [hQ'apply]; ring
    rw [e]
    refine le_trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_le V hpd _ _) (max_le_max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius V hψ' hpd _) ?_)
    obtain ⟨-, -, hadd, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hpd
    refine le_trans (hadd _ _) (max_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius V hψ hpd _) ?_)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_eq_zero_of_mem_span V hpd (hψc s)]; positivity
  obtain ⟨c, hc⟩ := V.exists_val (max (max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε)) (1/2)) (by positivity)
    (max_le (max_le hrε'.le hrε.le) (by norm_num))
  have hvc : V.v c < 1 := by rw [hc]; exact max_lt (max_lt hrε' hrε) (by norm_num)
  obtain ⟨-, -, -, hle, -⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hpd
  have hag := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.sub_mem_span_distinguished_of_coord_sub_mem V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hpd (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (Q'.comp Lb.Φ) jT ht c hvc
    (fun s => (hle _ c).1 (by rw [hc]; exact le_trans (hs s) (le_max_left _ _)))
  obtain ⟨hQ', hdQ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') P₁ _ J' ε' ψ' hl₁ hJ' hψ'
  refine ⟨WittVector.constantCoeff.comp Q', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift V hQ' hpd
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p] at hx
    intro h0
    apply hl₁.2.1
    apply V.eq_zero
    rw [← hx]
    have hxe : WittVector.constantCoeff (Q' (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').α i)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (WittVector.constantCoeff.comp Q') := by
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
    rw [hxe, h0, map_zero]
  · have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift V hQ' hpd
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p] at hx
    have hxe : WittVector.constantCoeff (Q' (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord i ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').α i)) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') (WittVector.constantCoeff.comp Q') := by
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
    rw [← hxe, hx]; exact hl₁.2.2
  · ext s
    rw [RingHom.comp_apply, RingHom.comp_apply]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hjT s]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerConstantCoeff.constantCoeff_eq_of_sub_mem_span_p (hag s)
  · intro s
    have e : (WittVector.constantCoeff.comp Q') s - σ₁' s =
        WittVector.constantCoeff (ψ' (J' s) - MvPowerSeries.constantCoeff (J' s)) := by
      rw [hJ'.1, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hP₁]; rfl
    rw [e, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p]
    exact lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_sub_constantCoeff_le_ballRadius V hψ' hpd _) hrε'
  · have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') σ₁' (WittVector.constantCoeff.comp Q') = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' := by
      rw [← hdQ', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_tiltChartDist_of_cofactor_eq_zero V rfl, hP₁.1]
    rw [hdB, ← hrad]
    exact_mod_cast hrad'

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonLiftTilt
