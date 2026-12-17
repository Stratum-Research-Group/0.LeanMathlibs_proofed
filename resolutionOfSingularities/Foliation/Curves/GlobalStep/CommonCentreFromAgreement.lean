import Foliation.Curves.GlobalStep.MirrorJoinAgreement
import Foliation.Curves.GlobalStep.StrongSeeing

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

theorem mem_posPart_of_centre_of_fn_nonneg {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K}
    {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) {W' V : Model k K}
    (hW' : IsFrameBlowupModel W β W') (hV : IsOpenSubspace V W') {p p' : IdealQuotientPresentation k K} (hs : SeesPresentationStrongly W β V p p') {w : AnalyticFrameLocus W β}
    {R : Subalgebra k K} (hR : R ∈ V) (hc : w.pt.HasCenter R) (h0 : 0 ≤ p.toFun W β w) : R ∈ effectiveLocus W p V := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have ht := (Seeing.strongSeeingSplitsBySign k K D X W β hX hF W' V hW' hV p p' hs).2.2
  have hw : w ∈ tube W β (effectiveLocus W p V) := by rw [ht]; exact ⟨⟨R, hR, hc⟩, h0⟩
  obtain ⟨R₃, hR₃, hc₃⟩ := hw
  obtain ⟨J, hJ, rfl⟩ := hW'
  have hv : IsNormalVariety (normalizedBlowup W J) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ.1).1
  have : R₃ = R := (ChartProperties.valuationPointAxioms k).cen_uniq hv (hV.1 hR₃.1) (hV.1 hR) hc₃ hc
  exact this ▸ hR₃

theorem commonCentreOnOverlap_of_secondBlowupAgreesWithJoinInMiddle (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) : CommonCentreOnOverlap.{u} := by
  intro k K _ _ _ _ D X W β hX hF E w hχ h3 h4
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hmir : E.side.pairData.IsMirror E.mirrorSide.pairData := E.isMirror
  have hq3 : (3 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.1

  have ht := tube_mergeBlowup_over_overlap_eq_chi_nonneg k K D X W β hX hF E.side.divisorData.blowupData
  have hw : w ∈ tube W β E.side.mergeBlowupOverOverlap := by
    show w ∈ tube W β (preimageModel E.side.divisorData.blowupData.mergeBlowup (E.side.divisorData.blowupData.pairData.preimageChiNonnegPart₀ ∩ E.side.divisorData.blowupData.pairData.preimageChiNonnegPart₁))
    rw [ht]; exact hχ
  obtain ⟨R, hRc, hc⟩ := hw
  have hRV : R ∈ E.side.mergeBlowup := hRc.1

  have hO : ∀ H : GluingSecondBlowupData D X W β, ∀ R ∈ H.mergeBlowup, w.pt.HasCenter R → 3 ≤ H.pairData.ψ w → R ∈ preimageModel H.mergeBlowup H.chiPsiGeThreePart := by
    intro H R hR hcR h3'
    have hR' := hR
    obtain ⟨R₁, hR₁P, -, -, -, -, -, -, hd₁⟩ := hR
    obtain ⟨-, R₀, hR₀χ, hd₀⟩ := hR₁P
    have hc₀ := FrameOfVariety.centre_of_dominates (FrameOfVariety.centre_of_dominates hcR hd₁) hd₀
    have hR₀3 : R₀ ∈ H.pairData.psiGePart 3 := by
      refine mem_posPart_of_centre_of_fn_nonneg hX hF ⟨H.pairData.modelIdeal₀, H.pairData.isFrameSupportedIdeal_isStructure₀.1, rfl⟩ H.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1 (H.pairData.seeψ₀ 3 hq3)
        hR₀χ.1 hc₀ ?_
      rw [H.pairData.ψ_fn 3 hq3]
      push_cast
      linarith
    exact ⟨hR', R₀, ⟨hR₀χ, hR₀3⟩, Seeing.dominates_trans hd₁ hd₀⟩

  have hRS0 : R ∈ E.secondBlowup₀ := by
    have h := hO E.side R hRV hc h3
    rw [← (hL7 k K D X W β hX hF E.side).1] at h
    exact h.1

  have hRV' : R ∈ E.mirrorSide.mergeBlowup := by
    have h := hRc
    rw [show E.side.mergeBlowupOverOverlap = preimageModel E.side.divisorData.blowupData.mergeBlowup (E.side.divisorData.blowupData.pairData.preimageChiNonnegPart₀ ∩ E.side.divisorData.blowupData.pairData.preimageChiNonnegPart₁) from rfl,
      mergeBlowup_over_overlap_eq_mirror hX hF E.side.divisorData.blowupData E.mirrorSide.divisorData.blowupData hmir] at h
    exact h.1
  have hψ' : E.mirrorSide.pairData.ψ w = 7 - E.side.pairData.ψ w := congrFun hmir.2.2.2.2.2.2.1 w
  have hRS1 : R ∈ E.secondBlowup₁ := by
    have h := hO E.mirrorSide R hRV' hc (by rw [hψ']; exact le_trans (by norm_num) (by linarith : (3 : ℝ) ≤ 7 - E.pairData.ψ w))
    rw [← (hL7 k K D X W β hX hF E.mirrorSide).1] at h
    exact h.1

  have hv0 : IsNormalVariety (normalizedBlowup W E.side.secondModelIdeal) := ((ChartProperties.normalizedBlowupChartDescription k).var hW E.side.secondBlowupOpenInModel.1.1).1
  have hv1 : IsNormalVariety (normalizedBlowup W E.mirrorSide.secondModelIdeal) := ((ChartProperties.normalizedBlowupChartDescription k).var hW E.mirrorSide.secondBlowupOpenInModel.1.1).1
  obtain ⟨J01, hJ01, hW01⟩ := E.side.divisorData.blowupData.mergeBlowupPreGoodInModel.1
  have hv01 : IsNormalVariety E.side.divisorData.blowupData.mergeModel := hW01 ▸ ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ01.1).1
  have hsub01 : E.side.mergeBlowup ⊆ E.side.divisorData.blowupData.mergeModel := E.side.divisorData.blowupData.mergeBlowupPreGoodInModel.2.1.1
  refine ⟨R, hc, hRS0, hRS1, hRc, ?_⟩
  rintro R' ((hR' | hR') | hR') hc'
  · exact (ChartProperties.valuationPointAxioms k).cen_uniq hv0 (E.side.secondBlowupOpenInModel.2.1.1 hR') (E.side.secondBlowupOpenInModel.2.1.1 hRS0) hc' hc
  · exact (ChartProperties.valuationPointAxioms k).cen_uniq hv1 (E.mirrorSide.secondBlowupOpenInModel.2.1.1 hR') (E.mirrorSide.secondBlowupOpenInModel.2.1.1 hRS1) hc' hc
  · exact (ChartProperties.valuationPointAxioms k).cen_uniq hv01 (hsub01 hR'.1) (hsub01 hRV) hc' hc

end Foliation.Curves.GlobalStep
