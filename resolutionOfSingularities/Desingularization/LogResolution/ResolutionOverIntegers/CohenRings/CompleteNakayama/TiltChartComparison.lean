import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.ChartDistanceOfLogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison NNReal
universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable (V : PerfectCompleteValuation p O) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']

theorem sub_mem_span_of_comp_sub_mem_span_tiltChart (hAC : MonicPolynomialsHaveRoots V) (C : StrictLogChart p n S) (C' : StrictLogChart p n S')
    (Lo : LogLift p (tiltChart C) (tiltChart C')) (Ls : LogLift p C C') (Del : S') (μ : Fin n → ℕ)
    (hΦ : Lo.Φ = Ls.Φ) (hTo : IsJacobianDeterminant V Lo Del) (hTs : IsJacobianDeterminant V Ls Del)
    (hNo : JacobianNormEqMonomial V (tiltChart C') Del μ) (hNs : JacobianNormEqMonomial V C' Del μ) (hbir : IsWeaklyBirational Ls)
    (j₁ j₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : IsLift V (tiltChart C') j₁ τ₁)
    (h₂ : IsLift V (tiltChart C') j₂ τ₂) (hD : IsDistinguished V (j₁ ((tiltChart C').definingEquation p)))
    (hsp : Ideal.span {j₂ ((tiltChart C').definingEquation p)} = Ideal.span {j₁ ((tiltChart C').definingEquation p)})
    (hag : ∀ s, j₁ (Lo.Φ s) - j₂ (Lo.Φ s) ∈ Ideal.span {j₁ ((tiltChart C').definingEquation p)}) :
    ∀ s', j₁ s' - j₂ s' ∈ Ideal.span {j₁ ((tiltChart C').definingEquation p)} := by
  classical
  have hp : ∀ j : S' →+* WittVector p O, j ((tiltChart C').definingEquation p) = (p : WittVector p O) :=
    fun j => by rw [tiltChart_definingEquation, map_natCast]
  set t₁ : S' →+* O := WittVector.constantCoeff.comp j₁ with ht₁
  set t₂ : S' →+* O := WittVector.constantCoeff.comp j₂ with ht₂
  have hL₁ : IsLift V C' j₁ τ₁ := h₁
  have hL₂ : IsLift V C' j₂ τ₂ := h₂
  have hxal : ∀ {j : S' →+* WittVector p O} {τ₀ : Fin n → O}, IsLift V C' j τ₀ →
      V.v (boundaryMonomialAt C' (WittVector.constantCoeff.comp j)) = V.v (∏ i, τ₀ i ^ C'.α i) := by
    intro j τ₀ hj
    rw [← untiltNorm_monomial_of_isLift V hj (isDistinguished_p V), untiltNorm_p]
    simp [boundaryMonomialAt, map_prod, map_pow]
  have htp : ∀ {j : S' →+* WittVector p O} {τ₀ : Fin n → O}, IsLift V C' j τ₀ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint V C' (WittVector.constantCoeff.comp j) := by
    intro j τ₀ hj
    refine ⟨fun h0 => hj.2.1 (V.eq_zero _ (by rw [← hxal hj, h0, map_zero])), by rw [hxal hj]; exact hj.2.2⟩
  obtain ⟨P₁, hT₁, -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) n S' C' t₁
  obtain ⟨P₂, hT₂, -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) n S' C' t₂
  obtain ⟨hP₁, hPD₁⟩ := teichmullerLiftIsChartLift V n S' C' t₁ P₁ (htp hL₁) hT₁
  obtain ⟨hP₂, hPD₂⟩ := teichmullerLiftIsChartLift V n S' C' t₂ P₂ (htp hL₂) hT₂
  have hc₁ := corresponds_of_isTeichmullerLift V hAC (htp hL₁) hT₁
  have hc₂ := corresponds_of_isTeichmullerLift V hAC (htp hL₂) hT₂
  have hk₁ := corresponds_comp_logLift V C C' Ls P₁ t₁ hPD₁ hc₁
  have hk₂ := corresponds_comp_logLift V C C' Ls P₂ t₂ hPD₂ hc₂
  have hσ : t₂.comp Ls.Φ = t₁.comp Ls.Φ := by
    ext s
    have h := hag s
    rw [hp, hΦ] at h
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h
    have := congrArg WittVector.constantCoeff hy
    rw [map_mul, PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, map_sub] at this
    simp only [RingHom.comp_apply, ht₁, ht₂]
    exact (sub_eq_zero.1 this.symm).symm
  rw [hσ] at hk₂
  obtain ⟨τa, hτa⟩ := exists_isLift_comp_toRingHom V Ls hP₁
  obtain ⟨τb, hτb⟩ := exists_isLift_comp_toRingHom V Ls hP₂
  have hDa := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C _ τa hτa
  have hDb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C _ τb hτb
  obtain ⟨hiff, hmax⟩ := correspondenceDistanceOfUniformNear V S hAC C _ _ τa τb _ _ hτa hτb hDa hDb hk₁ hk₂
  obtain ⟨hscΦ, hdΦ1⟩ := hiff.2 ⟨⟨0, by simp, fun s => by simp⟩, by rw [tiltDist_self]; exact zero_lt_one⟩
  have hmx := hmax hscΦ hdΦ1
  rw [tiltDist_self, show max (0 : ℝ≥0) (V.v (boundaryMonomialAt C (t₁.comp Ls.Φ))) = V.v (boundaryMonomialAt C (t₁.comp Ls.Φ)) from
    max_eq_right (by positivity)] at hmx
  have hdΦ : chartDistance V C (P₁.comp Ls.Φ) (P₂.comp Ls.Φ) ≤ V.v (boundaryMonomialAt C (t₁.comp Ls.Φ)) :=
    le_of_max_le_left (le_of_eq hmx)
  have hxP : ∀ l, P₁ (C'.coord l) - WittVector.teichmuller p (t₁ (C'.coord l)) ∈ Ideal.span {P₁ (C'.definingEquation p)} :=
    fun l => by
      rw [hT₁.2 l, sub_self]; exact Ideal.zero_mem _
  obtain ⟨hm_s, hlt_s⟩ := hNs P₁ _ hP₁ hPD₁
  set m := untiltNorm V (P₁ (C'.definingEquation p)) (P₁ Del) with hm
  have hmv : m = V.v (t₁ (∏ l, C'.coord l ^ μ l)) := by rw [hm_s, untiltNorm_apply_prod_pow_coord V hPD₁ hxP]
  have hY' : V.v (boundaryMonomialAt C' t₁) = untiltNorm V (P₁ (C'.definingEquation p)) (P₁ (∏ l, C'.coord l ^ C'.α l)) := by
    rw [untiltNorm_apply_prod_pow_coord V hPD₁ hxP]; simp [boundaryMonomialAt, map_prod, map_pow]
  have hY2 : V.v (boundaryMonomialAt C' t₁) < m ^ 2 := by rw [hY', hm_s]; exact hlt_s
  have hX : V.v (boundaryMonomialAt C (t₁.comp Ls.Φ)) < m ^ 2 := by rw [v_boundaryMonomialAt_comp_toRingHom]; exact hY2
  obtain ⟨hscP, hdP⟩ := isNear_and_chartDistance_mul_le_of_logLift V C C' Ls Del hTs hbir hAC P₁ P₂ _ _ hP₁ hP₂ hscΦ (lt_of_le_of_lt hdΦ hX)
  have hm1 : m ≤ 1 := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hPD₁).2.2.2.2.2.1 _
  have hm2 : m ^ 2 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have hdP' : chartDistance V C' P₁ P₂ < m := by
    have h0 : chartDistance V C' P₁ P₂ * m < m * m :=
      lt_of_le_of_lt hdP (lt_of_le_of_lt hdΦ (by rw [← sq]; exact hX))
    exact lt_of_mul_lt_mul_right h0 (by positivity)
  obtain ⟨hiff', hmax'⟩ := correspondenceDistanceOfUniformNear V S' hAC C' P₁ P₂ _ _ t₁ t₂ hP₁ hP₂ hPD₁ hPD₂ hc₁ hc₂
  obtain ⟨hscB, -⟩ := hiff'.1 ⟨hscP, lt_of_lt_of_le hdP' hm1⟩
  have hmx' := hmax' hscP (lt_of_lt_of_le hdP' hm1)
  have hdB : tiltDist V C' t₁ t₂ < m := by
    have h0 := max_lt hdP' (lt_of_lt_of_le hY2 hm2)
    rw [hmx'] at h0
    exact lt_of_le_of_lt (le_max_left _ _) h0
  have hsc_o : IsNear V (tiltChart C') j₁ j₂ := (isNear_iff_tiltUniformlyNear_of_cofactor_eq_zero V rfl j₁ j₂).2 hscB
  have hdo : chartDistance V (tiltChart C') j₁ j₂ = tiltDist V C' t₁ t₂ := chartDistance_eq_tiltDist_of_cofactor_eq_zero V rfl j₁ j₂
  obtain ⟨hm_o, -⟩ := hNo j₁ τ₁ h₁ hD
  have hmo : untiltNorm V (j₁ ((tiltChart C').definingEquation p)) (j₁ Del) = m := by
    rw [hm_o, hp, untiltNorm_p, hmv]; rfl
  exact sub_mem_span_of_isNear_of_chartDistance_lt V (tiltChart C) (tiltChart C') Lo Del hTo hAC j₁ j₂ τ₁ τ₂ h₁ h₂ hsp
    (fun i => hag _) hsc_o (by rw [hmo, hdo]; exact hdB)

theorem sub_mem_span_of_comp_sub_mem_span (hAC : MonicPolynomialsHaveRoots V) (C : StrictLogChart p n S) (C' : StrictLogChart p n S')
    (Lo : LogLift p C C') (Ls : LogLift p (tiltChart C) (tiltChart C')) (Del : S') (μ : Fin n → ℕ)
    (hΦ : Lo.Φ = Ls.Φ) (hTo : IsJacobianDeterminant V Lo Del) (hTs : IsJacobianDeterminant V Ls Del)
    (hNo : JacobianNormEqMonomial V C' Del μ) (hNs : JacobianNormEqMonomial V (tiltChart C') Del μ) (hbir : IsWeaklyBirational Ls)
    (j₁ j₂ : S' →+* WittVector p O) (τ₁ τ₂ : Fin n → O) (h₁ : IsLift V C' j₁ τ₁)
    (h₂ : IsLift V C' j₂ τ₂) (hD : IsDistinguished V (j₁ (C'.definingEquation p)))
    (hsp : Ideal.span {j₂ (C'.definingEquation p)} = Ideal.span {j₁ (C'.definingEquation p)})
    (hag : ∀ s, j₁ (Lo.Φ s) - j₂ (Lo.Φ s) ∈ Ideal.span {j₁ (C'.definingEquation p)}) :
    ∀ s', j₁ s' - j₂ s' ∈ Ideal.span {j₁ (C'.definingEquation p)} := by
  classical
  have hD₂ : IsDistinguished V (j₂ (C'.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S' C' j₂ τ₂ h₂
  have hsh := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.sharpSurjectiveOfAlgClosed V hAC
  choose σ₁ hσ₁ using fun i => hsh _ hD (j₁ (C'.coord i))
  choose σ₂ hσ₂ using fun i => hsh _ hD₂ (j₂ (C'.coord i))
  have hEveryPointCorrespondsToTilt := everyPointCorrespondsToTilt_of_untiltNormIsValuation V n S' (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd V)
    (teichmullerLiftIsChartLift V n S') hAC
  obtain ⟨t₁, ht₁σ, hc₁, -⟩ := hEveryPointCorrespondsToTilt C' j₁ τ₁ σ₁ h₁ hD hσ₁
  obtain ⟨t₂, -, hc₂, -⟩ := hEveryPointCorrespondsToTilt C' j₂ τ₂ σ₂ h₂ hD₂ hσ₂
  have hk₁ := corresponds_comp_logLift V C C' Lo j₁ t₁ hD hc₁
  have hk₂ := corresponds_comp_logLift V C C' Lo j₂ t₂ hD₂ hc₂
  obtain ⟨τa, hτa⟩ := exists_isLift_comp_toRingHom V Lo h₁
  obtain ⟨τb, hτb⟩ := exists_isLift_comp_toRingHom V Lo h₂
  have hDa := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C _ τa hτa
  have hDb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V n S C _ τb hτb
  obtain ⟨hiff, hmax⟩ := correspondenceDistanceOfUniformNear V S hAC C _ _ τa τb _ _ hτa hτb hDa hDb hk₁ hk₂
  have hspΦ : Ideal.span {(j₂.comp Lo.Φ) (C.definingEquation p)} = Ideal.span {j₁ (C'.definingEquation p)} := by
    rw [RingHom.comp_apply, Lo.map_equation_eq_unit_mul, map_mul, span_singleton_isUnit_mul (Lo.v_unit.map j₂), hsp]
  have hneg : ∀ s, j₂ (Lo.Φ s) - j₁ (Lo.Φ s) ∈ Ideal.span {j₁ (C'.definingEquation p)} := fun s => by
    have := (Ideal.neg_mem_iff _).2 (hag s); rwa [neg_sub] at this
  have hscΦ : IsNear V C (j₁.comp Lo.Φ) (j₂.comp Lo.Φ) :=
    isNear_of_sub_mem_span V (fun s => by rw [hspΦ]; exact hneg s)
  have hd0 : chartDistance V C (j₁.comp Lo.Φ) (j₂.comp Lo.Φ) = 0 :=
    chartDistance_eq_zero_of_sub_mem_span V hDb (fun s => by rw [hspΦ]; exact hneg s)
  have hmx := hmax hscΦ (by rw [hd0]; exact zero_lt_one)
  obtain ⟨hscB, -⟩ := hiff.1 ⟨hscΦ, by rw [hd0]; exact zero_lt_one⟩
  rw [hd0, show max (0 : ℝ≥0) (V.v (boundaryMonomialAt C (t₁.comp Lo.Φ))) = V.v (boundaryMonomialAt C (t₁.comp Lo.Φ)) from
    max_eq_right (by positivity)] at hmx
  have hdBΦ : tiltDist V C (t₁.comp Lo.Φ) (t₂.comp Lo.Φ) ≤ V.v (boundaryMonomialAt C (t₁.comp Lo.Φ)) := by
    have := le_max_left (tiltDist V C (t₁.comp Lo.Φ) (t₂.comp Lo.Φ)) (V.v (boundaryMonomialAt C (t₁.comp Lo.Φ)))
    rw [← hmx] at this; exact this
  obtain ⟨P₁, hT₁, -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) n S' (tiltChart C') t₁
  obtain ⟨P₂, hT₂, -⟩ := existsUniqueTeichmullerLift (p := p) (O := O) n S' (tiltChart C') t₂
  obtain ⟨hP₁, hPD₁⟩ := teichmullerLiftIsChartLift V n S' (tiltChart C') t₁ P₁ hc₁.1 hT₁
  obtain ⟨hP₂, hPD₂⟩ := teichmullerLiftIsChartLift V n S' (tiltChart C') t₂ P₂ hc₂.1 hT₂
  have hccP : ∀ {t : S' →+* O} {P : S' →+* WittVector p O}, IsTeichmullerLift (tiltChart C') t P →
      WittVector.constantCoeff.comp (P.comp Ls.Φ) = t.comp Lo.Φ := fun hT => by
    ext s; simp [constantCoeff_apply_of_isTeichmullerLift hT, hΦ]
  have hscPΦ : IsNear V (tiltChart C) (P₁.comp Ls.Φ) (P₂.comp Ls.Φ) := by
    rw [isNear_iff_tiltUniformlyNear_of_cofactor_eq_zero V rfl, hccP hT₁, hccP hT₂]; exact hscB
  have hdPΦ : chartDistance V (tiltChart C) (P₁.comp Ls.Φ) (P₂.comp Ls.Φ) =
      tiltDist V C (t₁.comp Lo.Φ) (t₂.comp Lo.Φ) := by
    rw [chartDistance_eq_tiltDist_of_cofactor_eq_zero V rfl, hccP hT₁, hccP hT₂]; rfl
  have hxP : ∀ l, P₁ ((tiltChart C').coord l) - WittVector.teichmuller p (t₁ ((tiltChart C').coord l)) ∈
      Ideal.span {P₁ ((tiltChart C').definingEquation p)} := fun l => by
    rw [hT₁.2 l, sub_self]; exact Ideal.zero_mem _
  obtain ⟨hm_s, hlt_s⟩ := hNs P₁ _ hP₁ hPD₁
  set m := untiltNorm V (P₁ ((tiltChart C').definingEquation p)) (P₁ Del) with hm
  have hmv : m = V.v (t₁ (∏ l, C'.coord l ^ μ l)) := by rw [hm_s, untiltNorm_apply_prod_pow_coord V hPD₁ hxP]; rfl
  have hY' : V.v (boundaryMonomialAt C' t₁) =
      untiltNorm V (P₁ ((tiltChart C').definingEquation p)) (P₁ (∏ l, (tiltChart C').coord l ^ (tiltChart C').α l)) := by
    rw [untiltNorm_apply_prod_pow_coord V hPD₁ hxP]; simp [boundaryMonomialAt, map_prod, map_pow]
  have hY2 : V.v (boundaryMonomialAt C' t₁) < m ^ 2 := by rw [hY', hm_s]; exact hlt_s
  have hX : V.v (boundaryMonomialAt C (t₁.comp Lo.Φ)) < m ^ 2 := by rw [v_boundaryMonomialAt_comp_toRingHom]; exact hY2
  obtain ⟨hscP, hdP⟩ := isNear_and_chartDistance_mul_le_of_logLift V (tiltChart C) (tiltChart C') Ls Del hTs hbir hAC P₁ P₂ _ _ hP₁ hP₂ hscPΦ
    (by rw [hdPΦ]; exact lt_of_le_of_lt hdBΦ hX)
  have hm1 : m ≤ 1 := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) _ hPD₁).2.2.2.2.2.1 _
  have hm2 : m ^ 2 ≤ m := pow_le_of_le_one (by positivity) hm1 (by norm_num)
  have hdB : tiltDist V C' t₁ t₂ < m := by
    have h0 : chartDistance V (tiltChart C') P₁ P₂ * m < m * m :=
      lt_of_le_of_lt hdP (by rw [hdPΦ, ← sq]; exact lt_of_le_of_lt hdBΦ hX)
    have h1 := lt_of_mul_lt_mul_right h0 (by positivity)
    rwa [chartDistance_eq_tiltDist_of_cofactor_eq_zero V rfl, hT₁.1, hT₂.1] at h1
  obtain ⟨hiff', hmax'⟩ := correspondenceDistanceOfUniformNear V S' hAC C' j₁ j₂ τ₁ τ₂ t₁ t₂ h₁ h₂ hD hD₂ hc₁ hc₂
  have hscB' : TiltUniformlyNear V t₁ t₂ := by
    have := (isNear_iff_tiltUniformlyNear_of_cofactor_eq_zero V rfl P₁ P₂).1 hscP
    rwa [hT₁.1, hT₂.1] at this
  obtain ⟨hsc_o, hd_o1⟩ := hiff'.2 ⟨hscB', lt_of_lt_of_le hdB hm1⟩
  have hmx' := hmax' hsc_o hd_o1
  have hd_o : chartDistance V C' j₁ j₂ < m := by
    have h0 := max_lt hdB (lt_of_lt_of_le hY2 hm2)
    rw [← hmx'] at h0
    exact lt_of_le_of_lt (le_max_left _ _) h0
  obtain ⟨hm_o, -⟩ := hNo j₁ τ₁ h₁ hD
  have hmo : untiltNorm V (j₁ (C'.definingEquation p)) (j₁ Del) = m := by
    rw [hm_o, untiltNorm_apply_prod_pow_coord V hD (fun l => by rw [ht₁σ l]; exact hσ₁ l), hmv]
  exact sub_mem_span_of_isNear_of_chartDistance_lt V C C' Lo Del hTo hAC j₁ j₂ τ₁ τ₂ h₁ h₂ hsp (fun i => hag _) hsc_o (by rw [hmo]; exact hd_o)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance
