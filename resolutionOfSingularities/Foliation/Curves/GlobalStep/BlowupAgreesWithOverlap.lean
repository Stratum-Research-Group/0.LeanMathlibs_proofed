import Foliation.Curves.GlobalStep.BlowupLocusOverOverlap
import Foliation.Curves.GlobalStep.CommonCentreFromAgreement

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem secondBlowupAgreesWithJoinInMiddle : SecondBlowupAgreesWithJoinInMiddle.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hW₀v : IsNormalVariety G.divisorData.blowupData.pairData.normalizedBlowup₀ := GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G.divisorData.blowupData.pairData
  have hSig0 : G.secondBlowupGlued = normalizedBlowup G.centreBlowup G.secondBlowupCentre := GluingDivisorData.sig0_eq_nbl_secondBlowupCentre hX hF G.divisorData bracketPushforwardIntegralClosureBound G.secondMult
  have hS' := preimageModel_sig'_eq_preimageModel_overlap hX hF G.divisorData
  have hc3I : IsCoherentIdeal G.centreBlowup G.secondBlowupCentre := GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData bracketPushforwardIntegralClosureBound G.secondMult
  have hpt : ∀ R ∈ preimageModel G.mergeBlowup G.chiPsiGeThreePart, R ∈ G.centreBlowup ∧
      ∀ e : K, G.divisorData.deltaDiffIdeal R = spanIn R {e} → G.secondBlowupCentre R = spanIn R {e ^ (G.secondMult / G.divisorData.deltaDiffMult)} := by
    intro R hR
    have hRS : R ∈ preimageModel G.centreBlowup G.chiPsiGeThreePart := by
      show R ∈ preimageModel G.divisorData.centreBlowup (G.divisorData.blowupData.pairData.chiNonnegPart₀ ∩ G.divisorData.blowupData.pairData.psiGePart 3)
      rw [hS']; exact hR
    obtain ⟨hRV, R₀, hR₀, hd⟩ := hR
    exact ⟨hRS.1, fun e he => secondBlowupCentre_eq_spanIn_pow_on_overlap hX hF G.divisorData G.isSecondBlowupMultiple hR₀ hRV hd he⟩
  have hSv : ∀ R ∈ G.centreBlowup, IsNormalVariety G.centreBlowup := fun R hR => GluingDivisorData.isVariety_Sig' hX hF G.divisorData (GluingDivisorData.v₀'_nonempty_of_mem_Sig' _ hR)
  have hmem : ∀ R ∈ preimageModel G.mergeBlowup G.chiPsiGeThreePart, R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := by
    intro R hR
    obtain ⟨hRS, hc3⟩ := hpt R hR
    obtain ⟨e, he, -⟩ := G.divisorData.isDeltaDiffIdeal.2.2.2 R hR.1
    exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ (hSv R hRS) hc3I hRS).2 ⟨_, hc3 e he⟩
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [hSig0]
    ext R
    constructor
    · rintro ⟨hRn, R₀, hR₀, hd⟩
      obtain ⟨R₁, hR₁, hd1⟩ := over_nbl_self _ _ R hRn
      obtain ⟨R₂, hR₂, hd2⟩ := over_nbl_self _ _ R₁ hR₁
      have hnv := ((ChartProperties.normalizedBlowupChartDescription k).var (hSv R₁ hR₁) hc3I).1
      have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hnv hRn
      have h20 : R₂ = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hW₀v ((GluingDivisorData.isOpenIn_V₀' hX hF G.divisorData.blowupData.pairData).1 hR₂)
        ((GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.divisorData.blowupData.pairData).1 hR₀.1) hRl (Seeing.dominates_trans hd1 hd2) hd
      subst h20
      have hR₁p : R₁ ∈ preimageModel G.mergeBlowup G.chiPsiGeThreePart := by
        have : R₁ ∈ preimageModel G.divisorData.centreBlowup (G.divisorData.blowupData.pairData.chiNonnegPart₀ ∩ G.divisorData.blowupData.pairData.psiGePart 3) := ⟨hR₁, R₂, hR₀, hd2⟩
        rw [hS'] at this; exact this
      have hR₁n := hmem R₁ hR₁p
      have : R = R₁ := (ChartProperties.normalVarietyProperties k).dom_eq hnv hRn hR₁n hRl (Seeing.dominates_refl R) hd1
      subst this
      exact hR₁p
    · intro hR
      exact ⟨hmem R hR, hR.2⟩
  ·
    intro R hR
    refine ⟨hmem R hR, fun e₃ e he0 he₃ he => ?_⟩
    obtain ⟨hRS, hc3⟩ := hpt R hR
    have hpull : pullback G.centreBlowup G.secondBlowupCentre R = G.secondBlowupCentre R := (ChartProperties.idealSheafAxioms k).pull_self (hSv R hRS) hc3I hRS
    rw [hpull, hc3 e he] at he₃
    exact GluingBlowupData.isUnitIn_div_of_spanIn_eq (pow_ne_zero _ he0) he₃.symm
  ·
    intro w hχ hψ
    have htube : w ∈ tube W β G.divisorData.blowupData.mergeBlowup := by
      have h := G.divisorData.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart.2.2.2
      change tube W β G.divisorData.blowupData.mergeBlowup = _ at h
      rw [h]; exact hχ
    obtain ⟨R', hR', hc'⟩ := htube
    obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF G.divisorData.blowupData hR'
    obtain ⟨R₀, hR₀χ, hd⟩ := hOv R' hR'
    have hc₀ : w.pt.HasCenter R₀ := centre_of_dominates hc' hd
    have hR₀3 : R₀ ∈ G.divisorData.blowupData.pairData.psiGePart 3 := by
      refine mem_posPart_of_centre_of_fn_nonneg hX hF (GluingDivisorData.isFrameBlowupModel_normalizedBlowup₀ hX hF G.divisorData.blowupData.pairData) (GluingDivisorData.isOpenIn_structureSpace₀ G.divisorData.blowupData.pairData)
        (G.divisorData.blowupData.pairData.seeψ₀ 3 three_mem_psiThresholds) (GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀χ) hc₀ ?_
      rw [G.divisorData.blowupData.pairData.ψ_fn 3 three_mem_psiThresholds]
      have : (3 : ℝ) ≤ G.divisorData.blowupData.pairData.ψ w := hψ
      push_cast; linarith
    obtain ⟨φ, hφ0, hφ, hall⟩ := exists_generators_on_overlap hX hF G.divisorData ⟨hR₀χ, hR₀3⟩ hR' hd
    obtain ⟨e, he, -⟩ := G.divisorData.isDeltaDiffIdeal.2.2.2 R' hR'
    obtain ⟨hpa', hT, hTp, -, -⟩ := hall e he
    have hRl : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'
    have hdd : ∃ R ∈ G.divisorData.blowupData.pairData.chiNonnegPart₀, Dominates R' R := ⟨R₀, hR₀χ, hd⟩
    obtain ⟨haI, hacos, -, -⟩ := G.divisorData.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
    obtain ⟨-, haPI, haPpull, -, haPcos⟩ := G.divisorData.twistedPowIdeal_spec
    obtain ⟨hN, hIhI, hIhc, -⟩ := G.divisorData.isDeltaDiffIdeal
    have hcw : ∃ R ∈ G.divisorData.blowupData.pairData.chiNonnegPart₀, w.pt.HasCenter R := ⟨R₀, hR₀χ, hc₀⟩
    have hcw' : ∃ R ∈ G.divisorData.blowupData.mergeBlowup, w.pt.HasCenter R := ⟨R', hR', hc'⟩
    have hpI : ∀ J : IdealSheaf k K, IsCoherentIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ J → IsCoherentIdeal G.divisorData.blowupData.mergeBlowup (pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ J) :=
      fun J hJ => ((ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv hJ).1
    have hnp : ∀ J : IdealSheaf k K, IsCoherentIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ J →
        idealNorm G.divisorData.blowupData.mergeBlowup (pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ J) w.pt = idealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ J w.pt :=
      fun J hJ => (ChartProperties.valuationPointAxioms k).norm_pull hVχv hV01v hOv hJ hcw'

    have hbr : ∀ (c cT : IdealSheaf k K) (g : K), IsCoherentIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ c → IsCoherentIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ cT →
        pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ c R' = spanIn R' {g} → pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ cT R' = spanIn R' {g ^ G.divisorData.tauMult} →
        idealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ cT w.pt = idealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ c w.pt ^ G.divisorData.tauMult := by
      intro c cT g hc hcT hg hgT
      have hcm : IsCoherentIdeal G.divisorData.blowupData.pairData.chiNonnegPart₀ (powIdeal c G.divisorData.tauMult) := ((ChartProperties.idealSheafAxioms k).ops hc hc).2.2.1 _
      rw [← hnp cT hcT, inorm_eq_of_stalk_eq hV01v (hpI cT hcT) (hpI _ hcm) hR' hc' ?_, hnp _ hcm,
        ((ChartProperties.valuationPointAxioms k).norm_ops hVχv hc hc hcw).2.2.1]
      rw [hgT, ((ChartProperties.idealSheafAxioms k).pull_ops (I := c) (J := c) hVχv hRl hdd).2.2, IdealExtension.powIdeal_eq_spanIn_pow hg]
    have hnT := hbr _ _ φ haI G.divisorData.isTwistedBracketPower_centre.1 hφ hT
    have hnTp := hbr _ _ _ haPI G.divisorData.isTwistedBracketPower_twisted.1 hpa' hTp

    have hpaI := hpI _ haI
    have hpaM : IsCoherentIdeal G.divisorData.blowupData.mergeBlowup (powIdeal (pullback G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre) G.divisorData.twistExp) :=
      ((ChartProperties.idealSheafAxioms k).ops hpaI hpaI).2.2.1 _
    have hnP : idealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ (G.divisorData.blowupData.twistedPowIdeal G.divisorData.deltaDiffIdeal G.divisorData.twistExp) w.pt =
        idealNorm G.divisorData.blowupData.mergeBlowup G.divisorData.deltaDiffIdeal w.pt * idealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre w.pt ^ G.divisorData.twistExp := by
      rw [← hnp _ haPI, inorm_eq_of_stalk_eq hV01v (hpI _ haPI) ((ChartProperties.idealSheafAxioms k).ops hIhI hpaM).1 hR' hc' (haPpull R' hR'),
        ((ChartProperties.valuationPointAxioms k).norm_ops hV01v hIhI hpaM hcw').1, ((ChartProperties.valuationPointAxioms k).norm_ops hV01v hpaI hpaI hcw').2.2.1, hnp _ haI]

    have hbW₀ := GluingDivisorData.isFrameBlowupModel_normalizedBlowup₀ hX hF G.divisorData.blowupData.pairData
    have hpa : 0 < idealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre w.pt :=
      GluingDivisorData.inorm_pos_of_isCosupportedIn hWv hβ hbW₀ (GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.divisorData.blowupData.pairData) haI hacos w hR₀χ hc₀
    have hpIh : 0 < idealNorm G.divisorData.blowupData.mergeBlowup G.divisorData.deltaDiffIdeal w.pt :=
      GluingDivisorData.inorm_pos_of_isCosupportedIn hWv hβ G.divisorData.blowupData.mergeBlowupPreGoodInModel.1 G.divisorData.blowupData.mergeBlowupPreGoodInModel.2.1 hIhI hIhc w hR' hc'

    have hm : (0 : ℝ) < G.divisorData.tauMult := by exact_mod_cast GluingDivisorData.m_pos G.divisorData
    have hNr : (0 : ℝ) < G.divisorData.deltaDiffMult := by exact_mod_cast hN
    have hAw : G.divisorData.tauBracketVal w = negLogIdealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre w.pt := by
      unfold GluingDivisorData.tauBracketVal negLogIdealNorm; rw [hnT, Real.log_pow]; field_simp
    have hApw : G.divisorData.twistedTauBracketVal w = negLogIdealNorm G.divisorData.blowupData.mergeBlowup G.divisorData.deltaDiffIdeal w.pt + G.divisorData.twistExp * negLogIdealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre w.pt := by
      unfold GluingDivisorData.twistedTauBracketVal negLogIdealNorm; rw [hnTp, Real.log_pow, hnP, Real.log_mul hpIh.ne' (pow_pos hpa _).ne', Real.log_pow]
      field_simp; ring
    have hC₁ : (0 : ℝ) < G.divisorData.centreValBound := by exact_mod_cast G.divisorData.centreVal_le.1
    have hb1 := (G.divisorData.centreVal_le.2 w hχ).1
    have hb2 := (G.divisorData.centreVal_le.2 w hχ).2
    have hwa' : negLogIdealNorm G.divisorData.blowupData.mergeBlowup G.divisorData.deltaDiffIdeal w.pt + G.divisorData.twistExp * negLogIdealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre w.pt ≤ G.divisorData.twistExp * G.divisorData.centreValBound := by
      have : negLogIdealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ (G.divisorData.blowupData.twistedPowIdeal G.divisorData.deltaDiffIdeal G.divisorData.twistExp) w.pt =
          negLogIdealNorm G.divisorData.blowupData.mergeBlowup G.divisorData.deltaDiffIdeal w.pt + G.divisorData.twistExp * negLogIdealNorm G.divisorData.blowupData.pairData.chiNonnegPart₀ G.divisorData.blowupData.mergeCentre w.pt := by
        unfold negLogIdealNorm; rw [hnP, Real.log_mul hpIh.ne' (pow_pos hpa _).ne', Real.log_pow]; ring
      rw [← this]; exact hb2
    have hψ' : (3 : ℝ) ≤ G.divisorData.blowupData.pairData.ψ w := hψ
    have hbw : 2 * G.divisorData.centreValBound ≤ G.divisorData.bFun w := by
      unfold GluingDivisorData.bFun
      have hmax : (2 : ℝ) ≤ max 0 (G.divisorData.blowupData.pairData.ψ w - 1) := le_max_of_le_right (by linarith)
      nlinarith
    have hMr : (0 : ℝ) ≤ G.divisorData.twistExp := Nat.cast_nonneg _
    have hAb : G.divisorData.tauBracketValMin w = G.divisorData.tauBracketVal w := by
      unfold GluingDivisorData.tauBracketValMin; rw [min_eq_left]; rw [hAw]; linarith
    have hAbp : G.divisorData.twistedTauBracketValMin w = G.divisorData.twistedTauBracketVal w := by
      unfold GluingDivisorData.twistedTauBracketValMin; rw [min_eq_left]; rw [hApw]
      have : (G.divisorData.twistExp : ℝ) * G.divisorData.centreValBound ≤ G.divisorData.twistExp * G.divisorData.bFun w := mul_le_mul_of_nonneg_left (by linarith) hMr
      linarith
    have hH : G.divisorData.defectFun w = G.divisorData.deltaDiffVal w := by
      unfold GluingDivisorData.defectFun GluingDivisorData.deltaDiffVal GluingBlowupData.deltaDiffVal
      rw [hAbp, hAb, hApw, hAw]
      ring
    have hwhC := G.divisorData.deltaDiffVal_le.2 w hχ
    have hC : (0 : ℝ) < G.divisorData.deltaDiffBound := by exact_mod_cast G.divisorData.deltaDiffVal_le.1
    have hτ : G.divisorData.deltaDiffVal w ≤ G.divisorData.tauFun w := by
      unfold GluingDivisorData.tauFun
      have hmax : (1 : ℝ) ≤ max 0 (G.divisorData.blowupData.pairData.ψ w - 2) := le_max_of_le_right (by linarith)
      have : G.divisorData.blowupData.deltaDiffVal G.divisorData.deltaDiffMult G.divisorData.deltaDiffIdeal w ≤ G.divisorData.deltaDiffBound := hwhC
      show G.divisorData.blowupData.deltaDiffVal G.divisorData.deltaDiffMult G.divisorData.deltaDiffIdeal w ≤ _
      nlinarith
    unfold GluingDivisorData.tauMinDefect
    rw [hH, min_eq_right hτ]

theorem commonCentreOnOverlap : CommonCentreOnOverlap.{u} := commonCentreOnOverlap_of_secondBlowupAgreesWithJoinInMiddle secondBlowupAgreesWithJoinInMiddle

end Foliation.Curves.GlobalStep
