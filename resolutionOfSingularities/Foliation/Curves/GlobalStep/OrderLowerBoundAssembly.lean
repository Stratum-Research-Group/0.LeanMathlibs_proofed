import Foliation.Curves.GlobalStep.OrderLowerBoundFromChartData

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem orderLowerBoundAtPrimeDivisor_of_localProps (hEx : ValuationChartDataExists.{u}) (hV : GeneratorValueOfBlowupCentre.{u}) (hBq : RatioAlgebraHasCentreAtPrimeDivisor.{u}) (hB1 : TDerivationStrictBoundOnIdeals.{u}) (hV3 : DerivationOrderLowerBoundAtPrimeDivisor.{u}) :
    OrderLowerBoundAtPrimeDivisor.{u} := by
  intro k K _ _ _ _ D X W β hX hF h4 G E hE hES hEZ ν hν OX hOX hνOX l hl e₃ he₃0 he₃ R₀ hR₀ hd g₀ hg f hf
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW'' := isPrincipalizingBlowupModel_nbl_secondModelIdeal hX hF h4 G
  have hW''v := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hW''
  have hW₀ := isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G
  have hm : 0 < G.divisorData.tauMult := G.divisorData.isTauAndBIdeals.1
  have hm' : 0 < G.secondMult := G.isSecondBlowupMultiple.1
  have hkk : G.secondMult / G.divisorData.tauMult * G.divisorData.tauMult = G.secondMult := Nat.div_mul_cancel (dvd_trans (dvd_mul_right _ _) G.isSecondBlowupMultiple.2)
  set kk := G.secondMult / G.divisorData.tauMult with hkkdef
  have hνE : ValuationDominates ν (E : Set K) := valuationDominates_of_dominates'' hν (Seeing.dominates_refl E)
  have hνR₀ := valuationDominates_of_dominates_down hνE hd
  have hR₀W₀ : R₀ ∈ G.pairData.normalizedBlowup₀ := (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData).1 hR₀
  have hdOX : Dominates R₀ OX := centre_on_base_eq hX.1 hW₀ hR₀W₀ hν hνR₀ hOX hνOX
  have hEloc : IsLocalSubalgebra E := ((ChartProperties.subalgebraSpectrumProperties k).val (mem_or_inv_mem_of_isNormalizedValuationOf hν)).1
  have hnlc : ¬ InLogCanonicalLocus k D OX := by
    obtain ⟨-, OX', hOX', hdE', hn'⟩ := hEZ
    have := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hOX hOX' hEloc (dominates_of_valuationDominates hν hνOX) hdE'
    subst this; exact hn'
  by_cases hlD : l * D f = 0
  · rw [hlD, AddValuation.map_zero, nsmul_top_of_pos hm']; exact le_top
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hf
  obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hlD
  obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν hg.1
  obtain ⟨d3, hd3⟩ := exists_int_val_eq_of_ne_zero ν he₃0
  have hq : ν (g₀ ^ kk / e₃) = ((kk * c - d3 : ℤ) : WithTop ℤ) := by
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_inv, hc, hd3, nsmul_intCast_eq_mul,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, sub_eq_add_neg]
  rw [hq, ha, hb, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
  have hm'kk : (G.secondMult : ℤ) = kk * G.divisorData.tauMult := by exact_mod_cast hkk.symm
  by_cases hχ : R₀ ∈ G.pairData.chiNonnegPart₀
  swap
  ·
    obtain ⟨-, hER, hU⟩ := point_eq_centre_off_chiLocus hX hF h4 G hES hR₀ hd hχ
    subst hER
    have hd30 : d3 = 0 := by
      have h0 := valuation_eq_zero_of_mem_of_inv_mem hν he₃0 (hU e₃ he₃).1 (hU e₃ he₃).2.2
      rw [hd3] at h0; exact_mod_cast h0
    have hPD : IsPrimeDivisorPoint G.pairData.normalizedBlowup₀ E := ⟨hR₀W₀, hE.2⟩
    have hphi := ((hg.2 E hPD le_rfl ν hν OX hOX hνOX).2 hnlc l hl).1 f hf
    rw [ha, hc, hb, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at hphi
    rw [hd30, hm'kk]
    have hkk0 : (0 : ℤ) ≤ kk := by positivity
    nlinarith
  ·
    have hνdiv := isDivisorial_of_isPrimeDivisorPoint hW''v hE hν
    have hcfg : IsCentredConfig G ν E R₀ := ⟨hES, hνE, hEZ, hχ, hd⟩
    obtain ⟨L, _, _, _, _, ⟨dd⟩⟩ := hEx k K D X W β hX hF G ν hνdiv E R₀ hcfg
    obtain ⟨hδA, htA, ht0, hδt, hfπA, hfπ0, hδfπ, hfπpos, hI1, hI2, e, e', hmins⟩ := valuationChartData_facts hX hF h4 G hcfg dd
    obtain ⟨he, he', he0, he0', hemin, hemin'⟩ := id hmins
    obtain ⟨T, hT⟩ := exists_int_valuation_eq' dd.μ ht0
    obtain ⟨Av, hAv⟩ := exists_int_valuation_eq' dd.μ he0
    obtain ⟨Apv, hApv⟩ := exists_int_valuation_eq' dd.μ he0'
    obtain ⟨nn, bb, hbb, s, hs, y, hy⟩ := divisorialValuationHasCoordinates k L dd.μ dd.isDivisorial
    have hFG := fg_top_of_isDivisorial dd.μ dd.isDivisorial
    have hk := dd.isDivisorial.1
    obtain ⟨hHn, he₃v⟩ := hV k K D X W β hX hF G ν hνdiv E R₀ hcfg e₃ he₃0 he₃ L dd e e' hmins T Av Apv hT hAv hApv
    have hBqs := hBq k K D X W β hX hF G ν E R₀ hcfg hE hν L dd e e' hmins
    have hNN : 0 < G.divisorData.tauMult * G.divisorData.deltaDiffMult := Nat.mul_pos hm G.divisorData.isDeltaDiffIdeal.1
    have core := derivOrder_lower_bound_at_primeDivisor_of_stable_ideals hFG nn bb hbb dd.μ hk s hs y hy dd.chart.δ dd.chart.A' dd.nonneg_on_integralClosure hδA dd.tauRoot
      (dd.chart.δ dd.tauRoot / dd.tauRoot) htA hδt (by field_simp) T hT dd.zLocusEquation (dd.chart.δ dd.zLocusEquation / dd.zLocusEquation) hfπA hfπ0 hδfπ
      (by field_simp) hfπpos dd.firstTauIdeal dd.secondTauIdeal hI1 hI2 e e' he he' he0 he0' hemin hemin' Av Apv hAv hApv
      (G.divisorData.tauMult * G.divisorData.deltaDiffMult) G.divisorData.twistExp hNN hHn
      (fun hlt => (hB1 k K D X W β hX hF G ν E R₀ hcfg hE hν L dd e e' hmins T Av Apv hT hAv hApv hlt).1)
      (fun hlt => (hB1 k K D X W β hX hF G ν E R₀ hcfg hE hν L dd e e' hmins T Av Apv hT hAv hApv hlt).2)
      hBqs.1 hBqs.2
      (fun hlt hst => hV3 k K D X W β hX hF G ν E R₀ hcfg hE hν L dd e e' hmins T Av Apv hT hAv hApv hlt hst)
    have key := core (algebraMap K L f) ((map_ne_zero _).2 hf)

    set ch := dd.chart
    have hG0 : ch.G ≠ 0 := (ch.isDeltaLocalEquation R₀ dd.mem_spec_chart).1
    have hg0 : ch.g ≠ 0 := by
      intro h; have h2 := ch.g_pow; rw [h, zero_pow ch.m_pos.ne'] at h2
      exact hG0 ((map_eq_zero (algebraMap K L)).1 h2.symm)
    obtain ⟨γ, hγ⟩ := exists_int_valuation_eq' dd.μ hg0
    have hνG : ν ch.G = (c : WithTop ℤ) := by
      have hGe : IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ ch.G := by rw [← dd.chart_index_eq]; exact ch.isDeltaLocalEquation R₀ dd.mem_spec_chart
      have hu := localEquationsDifferByUnit k K D X G.pairData.normalizedBlowup₀ hX hW₀ R₀ hR₀W₀ G.divisorData.tauMult G.divisorData.tauMult g₀ ch.G hm hm hg hGe
      have h0 := valuation_eq_zero_of_mem_of_inv_mem hν hu.2.1 (hd.1 hu.1) (hd.1 hu.2.2)
      obtain ⟨c', hc'⟩ := exists_int_val_eq_of_ne_zero ν hG0
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, AddValuation.map_pow,
        hc, hc', nsmul_intCast_eq_mul, nsmul_intCast_eq_mul] at h0
      have h1 : (G.divisorData.tauMult : ℤ) * c + -((G.divisorData.tauMult : ℤ) * c') = 0 := by exact_mod_cast h0
      have h2 : (G.divisorData.tauMult : ℤ) * (c - c') = 0 := by linarith
      have h3 : c - c' = 0 := (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hm.ne')
      rw [hc', show c' = c by omega]
    have hmγ : (G.divisorData.tauMult : ℤ) * γ = dd.ramificationIndex * c := by
      have h := congrArg dd.μ ch.g_pow
      rw [AddValuation.map_pow, hγ, dd.restrict_eq_nsmul, hνG, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, dd.chart_index_eq] at h
      exact_mod_cast h
    have hgen : IsLocalGeneratorAt k D OX ch.l := ch.isGeneratorAt R₀ dd.mem_spec_chart OX hOX hdOX
    have hbl : ν (ch.l * D f) = (b : WithTop ℤ) := by
      rw [← valuation_generator_mul_derivation_eq hl hgen (fun x hx => (hνOX x hx).1) f, hb]
    have hδf : dd.μ (ch.δ (algebraMap K L f)) = ((dd.ramificationIndex * b - γ : ℤ) : WithTop ℤ) := by
      rw [ch.δ_eq, AddValuation.map_mul, AddValuation.map_inv, hγ, dd.restrict_eq_nsmul, hbl, nsmul_intCast_eq_mul,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
      congr 1; ring
    rw [dd.restrict_eq_nsmul f, hδf, ha, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at key
    rw [dd.restrict_eq_nsmul e₃, hd3, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, WithTop.coe_inj] at he₃v

    set mn := min (((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * T) (Apv - G.divisorData.twistExp * Av)
    have hNNz : (0 : ℤ) < ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) := by exact_mod_cast hNN
    have hn0 : (0 : ℤ) < dd.ramificationIndex := by exact_mod_cast dd.ramificationIndex_pos
    have hprod : (0 : ℤ) < ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex := mul_pos hNNz hn0
    have hm'0 : (0 : ℤ) < G.secondMult := by exact_mod_cast hm'

    have step : ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * ((G.secondMult : ℤ) * a + (kk * c - d3)) ≤
        ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * ((G.secondMult : ℤ) * b) := by
      have e1 : ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * (kk * c) = ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * G.secondMult * γ := by
        rw [hm'kk]
        calc ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * (kk * c) = ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * kk * (dd.ramificationIndex * c) := by ring
          _ = ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * kk * (G.divisorData.tauMult * γ) := by rw [hmγ]
          _ = _ := by ring
      have e2 : ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * d3 = G.secondMult * mn := by
        have := he₃v; push_cast at this ⊢; linarith
      nlinarith
    exact le_of_mul_le_mul_left step hprod

end Foliation.Curves.GlobalStep
