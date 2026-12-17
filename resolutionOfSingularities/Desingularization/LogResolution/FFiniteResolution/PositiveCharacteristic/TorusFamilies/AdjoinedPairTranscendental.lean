import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.UnitConstantCoefficient
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitCoefficients

universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem adjoinedPairTranscendental_of_ballProperties (hb : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hNormalizedBlowupProperties : BirationalSubalgebras.NormalizedBlowupProperties k)
    (hvt : BirationalSubalgebras.ValuativeCriterion k) (hicl : BirationalSubalgebras.IntegralClosureProperties k) (hpt : BirationalSubalgebras.ValuativePointProperties k) (hM : BirationalSubalgebras.ModelProperties k) (hlf : BallAppending.LocalizationProperties k)
    (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hBallTranslationProperties : BallTranslationProperties k) : BallRankConditions.AdjoinedPairTranscendental k := by
  classical
  intro A B i T N s V Cf c J' c' mb E l p hset hc'M hmb hE hEpr u hu z hz hcz hTz hwl hp y hy hdy f hf hf' p₀ hp₀
    d hd hval
  obtain ⟨g, hg⟩ := hEpr z hz
  obtain ⟨R₀, hR₀, hdom, hloc, hmono, hspan, hER⟩ := exists_dominated_mem_monomials_of_pullback_eq_span hb hV hI hset hE hz hg
  have hg0 : g ≠ 0 := hmono.2.1
  have hgz : g ∈ z := hmono.1
  haveI : IsLocalRing z := DegreeZeroParts.isLocalRing_of_isLocalSubalgebra hloc
  obtain ⟨h, hhz, hfh⟩ := exists_mem_eq_mul_of_forall_tube_le_idealNorm hb hV hI hvt hicl hpt hset hE hz hg hf'
  have hfg : i f = g * h := by rw [hfh, mul_comm]
  have hmod : Cf.IsNormalizedBlowup Cf.X := (hM.self Cf).1
  have hop : IsOpenIn Cf.X Cf.X := CongruenceModNonUnits.isOpenIn_self Cf.var
  have hmem : ∀ q ∈ l, IsMember c z q := (hCh.word_ok c hz hwl).1
  have hkl : ∀ q ∈ l, Preserves q.τ (z : Set B.K) := fun q hq => (hCh.mapsCoeffsInto_of_isMember c Cf.var Cf.inv hz (hmem q hq)).1
  have hsl : ∀ q ∈ l, IsUnitMultiple (z : Set B.K) q.τ g := fun q hq => ((hCh.pi c hmod hop Cf.inv).2 z hz q (hmem q hq)).2 g hmono
  have hmemp : IsMember c' z p := Or.inr ⟨mb, hc'M ▸ List.mem_append_right _ (List.mem_singleton_self _), hp⟩
  have hkp : Preserves p.τ (z : Set B.K) := (hCh.mapsCoeffsInto_of_isMember c' Cf.var Cf.inv hz hmemp).1
  have hsp : IsUnitMultiple (z : Set B.K) p.τ g := ((hCh.pi c' hmod hop Cf.inv).2 z hz p hmemp).2 g hmono
  obtain ⟨τw, hτw, hmw⟩ := hSA.word_hom l
  have hwe : (wordExpansion l).τ = τw := funext fun x => (hτw x).symm
  have hkw : Preserves τw (z : Set B.K) := hwe ▸ hSA.word_keeps l z.zero_mem hkl
  have hsw : IsUnitMultiple (z : Set B.K) τw g := hwe ▸ hSA.word_scales l hkl hsl
  have hmp : IsConstantCoeffSection p.τ := p.id0
  have hunit : ∃ d', d' ≠ 0 ∧ IsUnitIn z (coeff d' (C g⁻¹ * p.τ (i f))) := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    obtain ⟨M, c'', c₁, hc'', hc₁, hrel⟩ := exists_subst_expansion_eq_of_isBallPresentation hb hV hI hNormalizedBlowupProperties hPowerSeriesHomExtensionLaws hBallTranslationProperties hset hz (hmb z hz p hp) hy hdy hp₀
    obtain ⟨-, -, -, -, hQ⟩ := exists_hasCoeffsIn_C_inv_mul_eq_mul p.τ hkp hg0 hsp hhz
    rw [← hfg] at hQ
    obtain ⟨x, hx, hxe⟩ := exists_coeff_subst_subst_eq_mul_nonUnitsIn hSA hb hloc c'' c₁ hc'' hc₁ hg0 hQ hcon d hd
    rw [← hrel (i f)] at hxe
    rw [hxe, u.mul g (hcz.1 hgz) x (hcz.1 hx.1)] at hval
    obtain ⟨hvg, hpos⟩ := toFun_le_idealNorm_and_pos hb hV hI hicl hpt hM hlf hset hE hz hg hu hcz
    have hvx : u.v x < 1 := ((hcz.2 x hx.1).2).2 hx.2
    rcases eq_or_lt_of_le (u.nonneg g) with h0 | h0
    · rw [← h0, zero_mul] at hval; linarith
    · have := mul_lt_of_lt_one_right h0 hvx; linarith
  obtain ⟨d', hd', hud⟩ := hunit
  rw [coeff_C_mul] at hud
  have hbz1 : inrDegreeZeroPart (1 : MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) B.K) = 1 := by
    rw [DegreeZeroParts.inrDegreeZeroPart_eq_of_field, DegreeZeroParts.inrDegreeZeroPart_one]
  have hone : IsUnitIn z (coeff 0 (1 : MvPowerSeries ((wordExpansion l).σ ⊕ Fin p.N) B.K)) := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_one]; exact RescaledCoefficients.isUnitIn_one z
  rw [hwe]
  by_cases hU : IsUnitIn z h
  · refine ⟨g, h, 1, 1, hmono, one_mem_monomials_of_mem hmono, hhz, z.one_mem, hasUnitCoeff_of_isUnitIn_coeff_zero ?_, hasUnitCoeff_of_isUnitIn_coeff_zero ?_, ?_⟩
    · rw [coeff_zero_compExpansion hmw hmp]; exact hU
    · rw [coeff_zero_compExpansion hmw hmp]; exact RescaledCoefficients.isUnitIn_one z
    · dsimp only
      have hG1 : MvPowerSeries.C (1 : B.K)⁻¹ * compExpansion τw p.τ (1 * 1) = 1 := by
        rw [inv_one, map_one, one_mul, mul_one, compExpansion_one]
      rw [hG1, hbz1, mul_one, one_mul]
      refine ⟨hasCoeffsIn_C_inv_mul_compExpansion_mul τw p.τ hkw hkp hg0 hsw hsp hhz, RescaledCoefficients.hasCoeffsIn_one, ⟨0, hone⟩, sumInrFinsupp d', ?_⟩
      rw [map_sub, coeff_sumInrFinsupp_inrDegreeZeroPart hd', sub_zero, coeff_C_mul, coeff_sumInrFinsupp_compExpansion hmw, ← hfg]
      exact hud
  · refine ⟨g, h + 1, g, 1, hmono, hmono, z.add_mem hhz z.one_mem, z.one_mem, hasUnitCoeff_of_isUnitIn_coeff_zero ?_,
      hasUnitCoeff_of_isUnitIn_coeff_zero ?_, ?_⟩
    · rw [coeff_zero_compExpansion hmw hmp]; exact isUnitIn_add_one hloc hhz hU
    · rw [coeff_zero_compExpansion hmw hmp]; exact RescaledCoefficients.isUnitIn_one z
    · dsimp only
      obtain ⟨τd, hτd⟩ := hSA.exists_powerSeriesHom_compose τw p.τ
      have hde : compExpansion τw p.τ = τd := funext fun x => (hτd x).symm
      have hG : HasCoeffsIn (z : Set B.K) (MvPowerSeries.C g⁻¹ * τd (g * 1)) := by
        rw [← hde]; exact hasCoeffsIn_C_inv_mul_compExpansion_mul τw p.τ hkw hkp hg0 hsw hsp z.one_mem
      have hG0 : coeff 0 (MvPowerSeries.C g⁻¹ * τd (g * 1)) = 1 := by
        rw [← hde]; exact coeff_zero_C_inv_mul_compExpansion_mul τw p.τ hmw hmp hg0 1
      have hFe : MvPowerSeries.C g⁻¹ * τd (g * (h + 1)) = MvPowerSeries.C g⁻¹ * τd (g * 1) * (τd h + 1) := by
        rw [map_mul, map_mul, map_add, map_one, mul_one, mul_assoc]
      rw [hde, hFe]
      set G := MvPowerSeries.C g⁻¹ * τd (g * 1) with hGdef
      set Y := τd h + 1 with hYdef
      have hbG : HasCoeffsIn (z : Set B.K) (inrDegreeZeroPart G) := DegreeZeroParts.hasCoeffsIn_inrDegreeZeroPart z hG
      have hbG0 : IsUnitIn z (coeff 0 (inrDegreeZeroPart G)) := by rw [coeff_zero_inrDegreeZeroPart, hG0]; exact RescaledCoefficients.isUnitIn_one z
      have hY : HasCoeffsIn (z : Set B.K) Y := by
        rw [hYdef, ← hde]
        exact RescaledCoefficients.hasCoeffsIn_add (hSA.dbl_keeps hkw hkp h hhz) RescaledCoefficients.hasCoeffsIn_one
      have hYY : HasCoeffsIn (z : Set B.K) (Y - inrDegreeZeroPart Y) := fun e => by
        rw [map_sub]; exact z.sub_mem (hY e) (DegreeZeroParts.hasCoeffsIn_inrDegreeZeroPart z hY e)
      have hph : ∃ e, e ≠ 0 ∧ IsUnitIn z (coeff e (p.τ h)) := by
        by_contra hcon
        simp only [not_exists, not_and] at hcon
        obtain ⟨U, hU', -, hUe, -⟩ := exists_hasCoeffsIn_C_inv_mul_eq_mul p.τ hkp hg0 hsp hhz
        have hspan' : spanIn z (nonUnitsIn z) = nonUnitsIn z := hb.nonU_add hloc
        have hN : HasCoeffsIn (nonUnitsIn z) (p.τ h) := by
          intro e
          by_cases he : e = 0
          · subst he; rw [coeff_zero_eq_constantCoeff_apply, hmp]; exact ⟨hhz, hU⟩
          · exact ⟨hkp h hhz e, hcon e he⟩
        have hN' : HasCoeffsIn (spanIn z (nonUnitsIn z)) (p.τ h) := by rw [hspan']; exact hN
        have hN2 := hSA.coefIn_mul hU' hN'
        rw [hspan', ← hUe, ← hfg] at hN2
        have h2 := (hN2 d').2
        rw [coeff_C_mul] at h2
        exact h2 hud
      obtain ⟨e, he, hue⟩ := hph
      have hYu : HasUnitCoeff z (Y - inrDegreeZeroPart Y) := by
        refine ⟨sumInrFinsupp e, ?_⟩
        rw [map_sub, coeff_sumInrFinsupp_inrDegreeZeroPart he, sub_zero, hYdef, map_add, ← hde, coeff_sumInrFinsupp_compExpansion hmw, coeff_one,
          if_neg (sumInrFinsupp_ne_zero he), add_zero]
        exact hue
      refine ⟨RescaledCoefficients.hasCoeffsIn_mul hG hY, hG, ⟨0, hbG0⟩, ?_⟩
      rw [mul_inrDegreeZeroPart_sub_eq_mul_sub]
      exact hasUnitCoeff_mul (RescaledCoefficients.hasCoeffsIn_mul hG hbG) hYY
        (hasUnitCoeff_mul hG hbG ⟨0, by rw [hG0]; exact RescaledCoefficients.isUnitIn_one z⟩ ⟨0, hbG0⟩) hYu

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
