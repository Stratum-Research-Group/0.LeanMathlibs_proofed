import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.NearnessOfLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.SpanMembershipOfNearness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.TiltLiftsAgree
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tilt_lifts_agree_of_agree_on_image (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S')
    (Lo : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (Ls : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Del : S') (μ : Fin n → ℕ)
    (hΦ : Lo.Φ = Ls.Φ) (hTo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsJacobianDeterminant V Lo Del) (hTs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsJacobianDeterminant V Ls Del)
    (hNo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.JacobianNormEqMonomial V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Del μ) (hNs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.JacobianNormEqMonomial V C' Del μ) (hbir : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsBirationalModEquation Ls)
    (j₁ j₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j₁ τ₁)
    (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j₂ τ₂) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)))
    (hsp : Ideal.span {j₂ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)} = Ideal.span {j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)})
    (hag : ∀ s, j₁ (Lo.Φ s) - j₂ (Lo.Φ s) ∈ Ideal.span {j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)}) :
    ∀ s', j₁ s' - j₂ s' ∈ Ideal.span {j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)} := by
  classical
  have hp : ∀ j : S' →+* WittVector p O, j ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p) = (p : WittVector p O) :=
    fun j => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChart_equation, map_natCast]
  set t₁ : S' →+* O := WittVector.constantCoeff.comp j₁ with ht₁
  set t₂ : S' →+* O := WittVector.constantCoeff.comp j₂ with ht₂
  have hL₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₁ τ₁ := h₁
  have hL₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₂ τ₂ := h₂
  have hxal : ∀ {j : S' →+* WittVector p O} {τ₀ : Fin n → O}, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j τ₀ →
      V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' (WittVector.constantCoeff.comp j)) = V.v (∏ i, τ₀ i ^ C'.α i) := by
    intro j τ₀ hj
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_monomial_of_isLift V hj (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isDistinguished_p V), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have htp : ∀ {j : S' →+* WittVector p O} {τ₀ : Fin n → O}, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j τ₀ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' (WittVector.constantCoeff.comp j) := by
    intro j τ₀ hj
    refine ⟨fun h0 => hj.2.1 (V.eq_zero _ (by rw [← hxal hj, h0, map_zero])), by rw [hxal hj]; exact hj.2.2⟩
  obtain ⟨P₁, hT₁, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' C' t₁
  obtain ⟨P₂, hT₂, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' C' t₂
  obtain ⟨hP₁, hPD₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' C' t₁ P₁ (htp hL₁) hT₁
  obtain ⟨hP₂, hPD₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' C' t₂ P₂ (htp hL₂) hT₂
  have hc₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.corresponds_of_isTeichmullerLift V hAC (htp hL₁) hT₁
  have hc₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.corresponds_of_isTeichmullerLift V hAC (htp hL₂) hT₂
  have hk₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V n n S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C C' Ls P₁ _ t₁ hP₁ hPD₁ hc₁
  have hk₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V n n S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C C' Ls P₂ _ t₂ hP₂ hPD₂ hc₂
  have hσ : t₂.comp Ls.Φ = t₁.comp Ls.Φ := by
    ext s
    have h := hag s
    rw [hp, hΦ] at h
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h
    have := congrArg WittVector.constantCoeff hy
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, map_sub] at this
    simp only [RingHom.comp_apply, ht₁, ht₂]
    exact (sub_eq_zero.1 this.symm).symm
  rw [hσ] at hk₂
  obtain ⟨τa, hτa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp V Ls hP₁
  obtain ⟨τb, hτb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp V Ls hP₂
  have hDa := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τa hτa
  have hDb := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τb hτb
  obtain ⟨hiff, hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist V S hAC C _ _ τa τb _ _ hτa hτb hDa hDb hk₁ hk₂
  obtain ⟨hscΦ, hdΦ1⟩ := hiff.2 ⟨fun s => by simp, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChartDist_self]; exact zero_lt_one⟩
  have hmx := hmax hscΦ hdΦ1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChartDist_self, show max (0 : ℝ≥0) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Ls.Φ))) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Ls.Φ)) from
    max_eq_right (by positivity)] at hmx
  have hdΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (P₁.comp Ls.Φ) (P₂.comp Ls.Φ) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Ls.Φ)) :=
    le_of_max_le_left (le_of_eq hmx)
  have hxP : ∀ l, P₁ (C'.coord l) - WittVector.teichmuller p (t₁ (C'.coord l)) ∈ Ideal.span {P₁ (C'.equation p)} :=
    fun l => by
      rw [hT₁.2 l, sub_self]; exact Ideal.zero_mem _
  obtain ⟨hm_s, hlt_s⟩ := hNs P₁ _ hP₁ hPD₁
  set m := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (P₁ (C'.equation p)) (P₁ Del) with hm
  have hmv : m = V.v (t₁ (∏ l, C'.coord l ^ μ l)) := by rw [hm_s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord V hPD₁ hxP]
  have hY' : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' t₁) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (P₁ (C'.equation p)) (P₁ (∏ l, C'.coord l ^ C'.α l)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord V hPD₁ hxP]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have hY2 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' t₁) < m ^ 2 := by rw [hY', hm_s]; exact hlt_s
  have hX : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Ls.Φ)) < m ^ 2 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_tiltUniformizer_comp]; exact hY2
  obtain ⟨hscP, hdP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isNear_and_chartDist_mul_le_of_logLift V C C' Ls Del hTs hbir hAC P₁ P₂ _ _ hP₁ hP₂ hscΦ (lt_of_le_of_lt hdΦ hX)
  have hmpos : 0 < m := by
    have h0 : 0 < m ^ 2 := lt_of_le_of_lt (by positivity) hX
    exact pos_of_ne_zero (fun h => by rw [h] at h0; simp at h0)
  have hm1 : m ≤ 1 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hPD₁).2.2.2.2.2.1 _
  have hm2 : m ^ 2 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have hdP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' P₁ P₂ < m := by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' P₁ P₂ * m < m * m :=
      lt_of_le_of_lt hdP (lt_of_le_of_lt hdΦ (by rw [← sq]; exact hX))
    exact lt_of_mul_lt_mul_right h0 (by positivity)
  obtain ⟨hiff', hmax'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist V S' hAC C' P₁ P₂ _ _ t₁ t₂ hP₁ hP₂ hPD₁ hPD₂ hc₁ hc₂
  obtain ⟨hscB, -⟩ := hiff'.1 ⟨hscP, lt_of_lt_of_le hdP' hm1⟩
  have hmx' := hmax' hscP (lt_of_lt_of_le hdP' hm1)
  have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C' t₁ t₂ < m := by
    have h0 := max_lt hdP' (lt_of_lt_of_le hY2 hm2)
    rw [hmx'] at h0
    exact lt_of_le_of_lt (le_max_left _ _) h0
  have hsc_o : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₁ j₂ := fun s => by
    have := hscB s
    simpa [ht₁, ht₂, map_sub] using this
  have hdo : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') j₁ j₂ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C' t₁ t₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_tiltChartDist_of_cofactor_eq_zero V rfl j₁ j₂
  obtain ⟨hm_o, -⟩ := hNo j₁ τ₁ h₁ hD
  have hmo : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) (j₁ Del) = m := by
    rw [hm_o, hp, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_p, hmv]; rfl
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.sub_mem_span_of_isNear_of_chartDist_lt V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Lo Del hTo hAC j₁ j₂ τ₁ τ₂ h₁ h₂ hsp
    (fun i => hag _) hsc_o (by rw [hmo, hdo]; exact hdB)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.TiltLiftsAgree
