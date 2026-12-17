import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.NearnessOfLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.SpanMembershipOfNearness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.UntiltNormMultiplicative
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceAlongLogLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondenceExists.TeichmullerSpans
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.LiftsAgreeOnImage
section
open NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tilt_chart_coordinates_eq (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (i : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).coord i = C.coord i := rfl
omit [Fact p.Prime] [CharP O p] [PerfectRing O p] in
@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tilt_chart_exponents_eq (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C).α = C.α := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.lifts_agree_of_agree_on_image (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S')
    (Lo : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (Ls : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (Del : S') (μ : Fin n → ℕ)
    (hΦ : Lo.Φ = Ls.Φ) (hTo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsJacobianDeterminant V Lo Del) (hTs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsJacobianDeterminant V Ls Del)
    (hNo : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.JacobianNormEqMonomial V C' Del μ) (hNs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.JacobianNormEqMonomial V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Del μ) (hbir : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.IsBirationalModEquation Ls)
    (j₁ j₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₁ τ₁)
    (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j₂ τ₂) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ (C'.equation p)))
    (hsp : Ideal.span {j₂ (C'.equation p)} = Ideal.span {j₁ (C'.equation p)})
    (hag : ∀ s, j₁ (Lo.Φ s) - j₂ (Lo.Φ s) ∈ Ideal.span {j₁ (C'.equation p)}) :
    ∀ s', j₁ s' - j₂ s' ∈ Ideal.span {j₁ (C'.equation p)} := by
  classical
  have hD₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₂ (C'.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' j₂ τ₂ h₂
  have hsh := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC
  choose σ₁ hσ₁ using fun i => hsh _ hD (j₁ (C'.coord i))
  choose σ₂ hσ₂ using fun i => hsh _ hD₂ (j₂ (C'.coord i))
  have hCE := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondenceExists_of_untiltNormIsValuation V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S') hAC
  obtain ⟨t₁, ht₁σ, hc₁, -⟩ := hCE C' j₁ τ₁ σ₁ h₁ hD hσ₁
  obtain ⟨t₂, -, hc₂, -⟩ := hCE C' j₂ τ₂ σ₂ h₂ hD₂ hσ₂
  have hk₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V n n S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C C' Lo j₁ τ₁ t₁ h₁ hD hc₁
  have hk₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift_of_untiltNormIsValuation V n n S S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hAC C C' Lo j₂ τ₂ t₂ h₂ hD₂ hc₂
  obtain ⟨τa, hτa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp V Lo h₁
  obtain ⟨τb, hτb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp V Lo h₂
  have hDa := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τa hτa
  have hDb := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τb hτb
  obtain ⟨hiff, hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist V S hAC C _ _ τa τb _ _ hτa hτb hDa hDb hk₁ hk₂
  have hspΦ : Ideal.span {(j₂.comp Lo.Φ) (C.equation p)} = Ideal.span {j₁ (C'.equation p)} := by
    rw [RingHom.comp_apply, Lo.map_relation, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.span_singleton_isUnit_mul (Lo.v_unit.map j₂), hsp]
  have hneg : ∀ s, j₂ (Lo.Φ s) - j₁ (Lo.Φ s) ∈ Ideal.span {j₁ (C'.equation p)} := fun s => by
    have := (Ideal.neg_mem_iff _).2 (hag s); rwa [neg_sub] at this
  have hscΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j₁.comp Lo.Φ) (j₂.comp Lo.Φ) := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_constantCoeff_lt_one_of_mem_span V hD (hneg s)
  have hd0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (j₁.comp Lo.Φ) (j₂.comp Lo.Φ) = 0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_zero_of_sub_mem_span V hDb (fun s => by rw [hspΦ]; exact hneg s)
  have hmx := hmax hscΦ (by rw [hd0]; exact zero_lt_one)
  obtain ⟨hscB, -⟩ := hiff.1 ⟨hscΦ, by rw [hd0]; exact zero_lt_one⟩
  rw [hd0, show max (0 : ℝ≥0) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Lo.Φ))) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Lo.Φ)) from
    max_eq_right (by positivity)] at hmx
  have hdBΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C (t₁.comp Lo.Φ) (t₂.comp Lo.Φ) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Lo.Φ)) := by
    have := le_max_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C (t₁.comp Lo.Φ) (t₂.comp Lo.Φ)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Lo.Φ)))
    rw [← hmx] at this; exact this
  obtain ⟨P₁, hT₁, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') t₁
  obtain ⟨P₂, hT₂, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') t₂
  obtain ⟨hP₁, hPD₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') t₁ P₁ hc₁.1 hT₁
  obtain ⟨hP₂, hPD₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V n S' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') t₂ P₂ hc₂.1 hT₂
  have hscPΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (P₁.comp Ls.Φ) (P₂.comp Ls.Φ) := fun s => by
    have := hscB s
    simp only [RingHom.comp_apply, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hT₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hT₂]
    rw [← hΦ]; exact this
  have hdPΦ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (P₁.comp Ls.Φ) (P₂.comp Ls.Φ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C (t₁.comp Lo.Φ) (t₂.comp Lo.Φ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_tiltChartDist_of_cofactor_eq_zero V rfl]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C _ _ = _
    congr 1 <;> ext s <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hT₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hT₂, hΦ]
  have hxP : ∀ l, P₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l) - WittVector.teichmuller p (t₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l)) ∈
      Ideal.span {P₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)} := fun l => by
    rw [hT₁.2 l, sub_self]; exact Ideal.zero_mem _
  obtain ⟨hm_s, hlt_s⟩ := hNs P₁ _ hP₁ hPD₁
  set m := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (P₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) (P₁ Del) with hm
  have hmv : m = V.v (t₁ (∏ l, C'.coord l ^ μ l)) := by rw [hm_s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord V hPD₁ hxP]; rfl
  have hY' : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' t₁) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (P₁ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').equation p)) (P₁ (∏ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').coord l ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C').α l)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord V hPD₁ hxP]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have hY2 : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' t₁) < m ^ 2 := by rw [hY', hm_s]; exact hlt_s
  have hX : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (t₁.comp Lo.Φ)) < m ^ 2 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_tiltUniformizer_comp]; exact hY2
  obtain ⟨hscP, hdP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.isNear_and_chartDist_mul_le_of_logLift V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') Ls Del hTs hbir hAC P₁ P₂ _ _ hP₁ hP₂ hscPΦ
    (by rw [hdPΦ]; exact lt_of_le_of_lt hdBΦ hX)
  have hmpos : 0 < m := by
    have h0 : 0 < m ^ 2 := lt_of_le_of_lt (by positivity) hX
    exact pos_of_ne_zero (fun h => by rw [h] at h0; simp at h0)
  have hm1 : m ≤ 1 := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hPD₁).2.2.2.2.2.1 _
  have hm2 : m ^ 2 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChartDist V C' t₁ t₂ < m := by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C') P₁ P₂ * m < m * m :=
      lt_of_le_of_lt hdP (by rw [hdPΦ, ← sq]; exact lt_of_le_of_lt hdBΦ hX)
    have h1 := lt_of_mul_lt_mul_right h0 (by positivity)
    rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.chartDist_eq_tiltChartDist_of_cofactor_eq_zero V rfl, hT₁.1, hT₂.1] at h1
  obtain ⟨hiff', hmax'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist V S' hAC C' j₁ j₂ τ₁ τ₂ t₁ t₂ h₁ h₂ hD hD₂ hc₁ hc₂
  have hscB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasSameCenter V t₁ t₂ := fun s => by
    have := hscP s
    rwa [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hT₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.constantCoeff_apply_of_isTeichmullerLift hT₂] at this
  obtain ⟨hsc_o, hd_o1⟩ := hiff'.2 ⟨hscB', lt_of_lt_of_le hdB hm1⟩
  have hmx' := hmax' hsc_o hd_o1
  have hd_o : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j₁ j₂ < m := by
    have h0 := max_lt hdB (lt_of_lt_of_le hY2 hm2)
    rw [← hmx'] at h0
    exact lt_of_le_of_lt (le_max_left _ _) h0
  obtain ⟨hm_o, -⟩ := hNo j₁ τ₁ h₁ hD
  have hmo : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) = m := by
    rw [hm_o, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord V hD (fun l => by rw [ht₁σ l]; exact hσ₁ l), hmv]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.sub_mem_span_of_isNear_of_chartDist_lt V C C' Lo Del hTo hAC j₁ j₂ τ₁ τ₂ h₁ h₂ hsp (fun i => hag _) hsc_o (by rw [hmo]; exact hd_o)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.LiftsAgreeOnImage
