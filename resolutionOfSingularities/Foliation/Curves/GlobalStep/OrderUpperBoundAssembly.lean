import Foliation.Curves.GlobalStep.OrderLowerBoundAssembly
import Foliation.Curves.GlobalStep.PhiUnderFiniteExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem finiteDimensional_kummerChart' (ch : KummerChart D X W V L) : FiniteDimensional K L := by
  have hgint : ∀ x ∈ insert ch.g (Set.range ch.t), IsIntegral K x := by
    rintro z (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.t_pow]; exact isIntegral_algebraMap)
  have h := IntermediateField.finiteDimensional_adjoin hgint
  rw [ch.adjoin_eq_top] at h
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

end

end

theorem orderUpperBoundAtDivisorial_of_localProps (hEx : ValuationChartDataExists.{u}) (hV : GeneratorValueOfBlowupCentre.{u}) (hV1 : DerivationOrderUpperBoundAtDivisorial.{u}) : OrderUpperBoundAtDivisorial.{u} := by
  intro k K _ _ _ _ D X W β hX hF h4 G ν hν R hR hνR hRZ OX hOX hνOX l hl e₃ he₃0 he₃ R₀ hR₀ hd g₀ hg
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW₀ := isPrincipalizingBlowupModel_normalizedBlowup₀ hX hF h4 G
  have hm : 0 < G.divisorData.tauMult := G.divisorData.isTauAndBIdeals.1
  have hm' : 0 < G.secondMult := G.isSecondBlowupMultiple.1
  have hkk : G.secondMult / G.divisorData.tauMult * G.divisorData.tauMult = G.secondMult := Nat.div_mul_cancel (dvd_trans (dvd_mul_right _ _) G.isSecondBlowupMultiple.2)
  set kk := G.secondMult / G.divisorData.tauMult with hkkdef
  have hm'kk : (G.secondMult : ℤ) = kk * G.divisorData.tauMult := by exact_mod_cast hkk.symm
  set E : Subalgebra k K := valuationSubalgebra ν hν.1
  have hνE : IsNormalizedValuationOf ν (E : Set K) := isNormalizedValuationOf_valuationSubalgebra hν
  have hEloc : IsLocalSubalgebra E := ((ChartProperties.subalgebraSpectrumProperties k).val (mem_or_inv_mem_of_isNormalizedValuationOf hνE)).1
  have hνR₀ := valuationDominates_of_dominates_down hνR hd
  have hR₀W₀ : R₀ ∈ G.pairData.normalizedBlowup₀ := (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData).1 hR₀
  have hdOX : Dominates R₀ OX := centre_on_base_eq hX.1 hW₀ hR₀W₀ hνE hνR₀ hOX hνOX
  have hnlc : ¬ InLogCanonicalLocus k D OX := by
    obtain ⟨-, OX', hOX', hdR', hn'⟩ := hRZ
    have := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hOX hOX' hEloc (dominates_of_valuationDominates hνE hνOX)
      (dominates_of_valuationDominates hνE (valuationDominates_of_dominates_down hνR hdR'))
    subst this; exact hn'

  obtain ⟨-, m0, hm0, heq0, hL0⟩ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1
  have hR₀Z : R₀ ∈ preimageNonGoodLocus D X G.pairData.normalizedBlowup₀ := ⟨hR₀W₀, OX, hOX, hdOX, hnlc⟩
  obtain ⟨g', hg'⟩ := heq0 R₀ hR₀
  have hLV₀ := hL0 ν hν R₀ hR₀ hνR₀ hR₀Z OX hOX hνOX l hl g' hg'
  obtain ⟨c, hc⟩ := exists_int_val_eq_of_ne_zero ν hg.1
  obtain ⟨c', hc'⟩ := exists_int_val_eq_of_ne_zero ν hg'.1
  have hcc : (G.divisorData.tauMult : ℤ) * c' = m0 * c := by
    have hu := localEquationsDifferByUnit k K D X G.pairData.normalizedBlowup₀ hX hW₀ R₀ hR₀W₀ G.divisorData.tauMult m0 g₀ g' hm hm0 hg hg'
    have hmem : ∀ x ∈ R₀, x ∈ E := fun x hx => (hνR₀ x hx).1
    have h0 := valuation_eq_zero_of_mem_of_inv_mem hνE hu.2.1 (hmem _ hu.1) (hmem _ hu.2.2)
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, AddValuation.map_pow,
      hc, hc', nsmul_intCast_eq_mul, nsmul_intCast_eq_mul] at h0
    have h1 : (m0 : ℤ) * c + -((G.divisorData.tauMult : ℤ) * c') = 0 := by exact_mod_cast h0
    linarith
  obtain ⟨f0, hf0, a0, b0, ha0, hb0, hle0⟩ := orderOfDerivationLE_exists_int_witness hm0 (by rw [← hc']; exact hLV₀)
  obtain ⟨d3, hd3⟩ := exists_int_val_eq_of_ne_zero ν he₃0
  have hq : ν (g₀ ^ kk / e₃) = ((kk * c - d3 : ℤ) : WithTop ℤ) := by
    rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_inv, hc, hd3, nsmul_intCast_eq_mul,
      ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, sub_eq_add_neg]
  rw [hq]
  have hm0z : (0 : ℤ) < m0 := by exact_mod_cast hm0
  have hmz : (0 : ℤ) < G.divisorData.tauMult := by exact_mod_cast hm
  have hkk0 : (0 : ℤ) ≤ kk := by positivity
  by_cases hχ : R₀ ∈ G.pairData.chiNonnegPart₀
  swap
  ·
    obtain ⟨-, hRR, hU⟩ := point_eq_centre_off_chiLocus hX hF h4 G hR hR₀ hd hχ
    have hmemR : ∀ x ∈ R, x ∈ E := fun x hx => (hνR x hx).1
    have hd30 : d3 = 0 := by
      have h0 := valuation_eq_zero_of_mem_of_inv_mem hνE he₃0 (hmemR _ (hU e₃ he₃).1) (hmemR _ (hU e₃ he₃).2.2)
      rw [hd3] at h0; exact_mod_cast h0
    refine orderOfDerivationLE_of_int_witness hf0 ha0 hb0 ?_
    rw [hd30, sub_zero, hm'kk]

    have h1 : (m0 : ℤ) * (kk * G.divisorData.tauMult * b0) ≤ m0 * (kk * G.divisorData.tauMult * a0 + kk * c) := by
      have := mul_le_mul_of_nonneg_left hle0 (mul_nonneg hkk0 hmz.le)
      nlinarith
    exact le_of_mul_le_mul_left h1 hm0z
  ·
    have hcfg : IsCentredConfig G ν R R₀ := ⟨hR, hνR, hRZ, hχ, hd⟩
    obtain ⟨L, _, _, _, _, ⟨dd⟩⟩ := hEx k K D X W β hX hF G ν hν R R₀ hcfg
    obtain ⟨hδA, htA, ht0, hδt, hfπA, hfπ0, hδfπ, hfπpos, hI1, hI2, e, e', hmins⟩ := valuationChartData_facts hX hF h4 G hcfg dd
    obtain ⟨he, he', he0, he0', hemin, hemin'⟩ := id hmins
    obtain ⟨T, hT⟩ := exists_int_valuation_eq' dd.μ ht0
    obtain ⟨Av, hAv⟩ := exists_int_valuation_eq' dd.μ he0
    obtain ⟨Apv, hApv⟩ := exists_int_valuation_eq' dd.μ he0'
    obtain ⟨hHn, he₃v⟩ := hV k K D X W β hX hF G ν hν R R₀ hcfg e₃ he₃0 he₃ L dd e e' hmins T Av Apv hT hAv hApv
    set ch := dd.chart
    have hNN : 0 < G.divisorData.tauMult * G.divisorData.deltaDiffMult := Nat.mul_pos hm G.divisorData.isDeltaDiffIdeal.1
    obtain ⟨gL, hgL0, hkey⟩ := derivOrder_upper_bound_min dd.μ ch.δ T (G.divisorData.tauMult * G.divisorData.deltaDiffMult) (Apv - G.divisorData.twistExp * Av)
      (hV1 k K D X W β hX hF G ν hν R R₀ hcfg L dd e e' hmins T Av Apv hT hAv hApv)

    haveI := finiteDimensional_kummerChart' ch
    have hgen : IsLocalGeneratorAt k D OX ch.l := ch.isGeneratorAt R₀ dd.mem_spec_chart OX hOX hdOX
    have hlch : ∀ f, ν (l * D f) = ν (ch.l * D f) := valuation_generator_mul_derivation_eq hl hgen (fun x hx => (hνOX x hx).1)
    set θK : Derivation k K K := ch.l • D with hθKdef
    have hθK : ∀ f, θK f = ch.l * D f := fun f => rfl
    have hθK0 : θK ≠ 0 := by
      intro h0
      have h1 : ν (l * D f0) = (b0 : WithTop ℤ) := hb0
      rw [hlch, ← hθK, h0, Derivation.zero_apply, AddValuation.map_zero] at h1
      exact WithTop.top_ne_coe h1
    obtain ⟨nK, bK, hbK, sK, hsK, yK, hyK⟩ := divisorialValuationHasCoordinates k K ν hν
    have hFGK := fg_top_of_isDivisorial ν hν
    obtain ⟨a, -, -, hphiK⟩ := derivationOrderEqMinCoefficientValuation k K hFGK nK bK hbK ν hν.1 sK hsK yK hyK θK hθK0
    set θL : Derivation k L L := ch.g • ch.δ with hθLdef
    have hG0 : ch.G ≠ 0 := (ch.isDeltaLocalEquation R₀ dd.mem_spec_chart).1
    have hg0 : ch.g ≠ 0 := by
      intro h; have h2 := ch.g_pow; rw [h, zero_pow ch.m_pos.ne'] at h2
      exact hG0 ((map_eq_zero (algebraMap K L)).1 h2.symm)
    have hθL : ∀ f : K, θL (algebraMap K L f) = algebraMap K L (θK f) := by
      intro f
      show ch.g * ch.δ (algebraMap K L f) = _
      rw [ch.δ_eq, ← mul_assoc, mul_inv_cancel₀ hg0, one_mul]; rfl
    obtain ⟨s'', hs''⟩ := dd.isDivisorial.2.1 1
    have hphiL := derivationOrderMulRamificationIndex k K L hFGK nK bK hbK ν hν.1 sK hsK yK hyK dd.μ dd.ramificationIndex dd.ramificationIndex_pos dd.restrict_eq_nsmul s''
      (by rw [hs'']; rfl) θK θL hθL a hphiK

    obtain ⟨γ, hγ⟩ := exists_int_valuation_eq' dd.μ hg0
    obtain ⟨p, hp⟩ := exists_int_valuation_eq' dd.μ hgL0
    have hδg0 : ch.δ gL ≠ 0 := by
      intro h0
      rw [h0, AddValuation.map_zero, nsmul_top_of_pos hNN, WithTop.top_add, hp, nsmul_intCast_eq_mul] at hkey
      exact WithTop.not_top_le_coe _ hkey
    obtain ⟨q, hq'⟩ := exists_int_valuation_eq' dd.μ hδg0
    set mn := min (((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * T) (Apv - G.divisorData.twistExp * Av)
    rw [hq', hp, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at hkey
    have hθLg : dd.μ (θL gL) = ((γ + q : ℤ) : WithTop ℤ) := by
      show dd.μ (ch.g * ch.δ gL) = _
      rw [AddValuation.map_mul, hγ, hq', ← WithTop.coe_add]
    have hL1 := hphiL.1 gL hgL0
    rw [hp, hθLg, one_nsmul, one_nsmul, ← WithTop.coe_add, WithTop.coe_le_coe] at hL1

    have hνG : ν ch.G = (c : WithTop ℤ) := by
      have hGe : IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ ch.G := by rw [← dd.chart_index_eq]; exact ch.isDeltaLocalEquation R₀ dd.mem_spec_chart
      have hu := localEquationsDifferByUnit k K D X G.pairData.normalizedBlowup₀ hX hW₀ R₀ hR₀W₀ G.divisorData.tauMult G.divisorData.tauMult g₀ ch.G hm hm hg hGe
      have hmem : ∀ x ∈ R₀, x ∈ E := fun x hx => (hνR₀ x hx).1
      have h0 := valuation_eq_zero_of_mem_of_inv_mem hνE hu.2.1 (hmem _ hu.1) (hmem _ hu.2.2)
      obtain ⟨c'', hc''⟩ := exists_int_val_eq_of_ne_zero ν hG0
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, AddValuation.map_pow,
        hc, hc'', nsmul_intCast_eq_mul, nsmul_intCast_eq_mul] at h0
      have h1 : (G.divisorData.tauMult : ℤ) * c + -((G.divisorData.tauMult : ℤ) * c'') = 0 := by exact_mod_cast h0
      have h2 : (G.divisorData.tauMult : ℤ) * (c - c'') = 0 := by linarith
      have h3 : c - c'' = 0 := (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hm.ne')
      rw [hc'', show c'' = c by omega]
    have hmγ : (G.divisorData.tauMult : ℤ) * γ = dd.ramificationIndex * c := by
      have h := congrArg dd.μ ch.g_pow
      rw [AddValuation.map_pow, hγ, dd.restrict_eq_nsmul, hνG, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, dd.chart_index_eq] at h
      exact_mod_cast h
    rw [dd.restrict_eq_nsmul e₃, hd3, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, WithTop.coe_inj] at he₃v

    obtain ⟨f, hf, cf, df, hcf, hdf, heqf⟩ := orderOfDerivationEq_exists_int_witness one_pos hphiK
    have hdf' : ν (l * D f) = (df : WithTop ℤ) := by rw [hlch, ← hθK]; exact hdf
    refine orderOfDerivationLE_of_int_witness hf hcf hdf' ?_
    have hdf2 : df = cf + a := by push_cast at heqf; linarith
    have hNNz : (0 : ℤ) < ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) := by exact_mod_cast hNN
    have hn0 : (0 : ℤ) < dd.ramificationIndex := by exact_mod_cast dd.ramificationIndex_pos
    have hprod : (0 : ℤ) < ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex := mul_pos hNNz hn0
    have hm'0 : (0 : ℤ) < G.secondMult := by exact_mod_cast hm'

    have hA : ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * (dd.ramificationIndex * a) ≤ ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * γ - mn := by
      have := mul_le_mul_of_nonneg_left hL1 hNNz.le
      nlinarith
    have step : ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * ((G.secondMult : ℤ) * df) ≤
        ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * ((G.secondMult : ℤ) * cf + (kk * c - d3)) := by
      have e1 : ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * (kk * c) = ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * G.secondMult * γ := by
        rw [hm'kk]
        calc ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * (kk * c) = ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * kk * (dd.ramificationIndex * c) := by ring
          _ = ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * kk * (G.divisorData.tauMult * γ) := by rw [hmγ]
          _ = _ := by ring
      have e2 : ((G.divisorData.tauMult * G.divisorData.deltaDiffMult : ℕ) : ℤ) * dd.ramificationIndex * d3 = G.secondMult * mn := by
        have := he₃v; push_cast at this ⊢; linarith
      rw [hdf2]
      nlinarith
    exact le_of_mul_le_mul_left step hprod

end Foliation.Curves.GlobalStep
