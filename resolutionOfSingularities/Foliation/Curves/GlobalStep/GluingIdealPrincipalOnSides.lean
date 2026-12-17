import Foliation.Curves.GlobalStep.PrincipalPullbackLemmas

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem principal_pull_Jst_on_psiLeLowPart {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) : ∀ R ∈ E.psiLeLowPart, IsPrincipalAt (pullback W E.gluingIdeal) R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hn₀, hd₀, hn₁, hd₁, hpr, hval, -⟩ := (gluingIdealsExist k K D X W β hX hF).2 E
  have hJ'0 := E.side.secondBlowupOpenInModel.1
  have hJ'1 := E.mirrorSide.secondBlowupOpenInModel.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ'0.1
  have hSig : E.side.secondBlowupGlued ⊆ normalizedBlowup W E.side.secondModelIdeal := E.side.secondBlowupOpenInModel.2.1.1
  have hOW : LiesOver (normalizedBlowup W E.side.secondModelIdeal) W := hva.2.1.1
  have hv₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW E.pairData.isFrameSupportedIdeal_isStructure₀.1.1
  have hN'0 : (0 : ℝ) ≤ E.gluingExponent := Nat.cast_nonneg _
  intro R hR
  have hRS : R ∈ E.side.secondBlowupGlued := hR.1
  have hRa : R ∈ normalizedBlowup W E.side.secondModelIdeal := hSig hRS
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hva.1 hRa
  obtain ⟨RW, hRW, hdW⟩ := hOW R hRa
  obtain ⟨R₀, hR₀, hd0⟩ := sig0_over_structureSpace₀ E.side R hRS
  have hR₀W : R₀ ∈ normalizedBlowup W E.pairData.modelIdeal₀ := E.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀
  have up : ∀ J : IdealSheaf k K, IsPrincipalAt (pullback W J) R₀ → IsPrincipalAt (pullback W J) R := fun J h =>
    principal_pull_of_dominates hW hv₀.1 hv₀.2.1.1 hR₀W hRl hd0 h
  obtain ⟨p1, p2, p3, p4⟩ := hpr R₀ (Or.inl hR₀)
  have hψ : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → E.pairData.ψ w ≤ 16/5 := fun w hc => by
    have hw : w ∈ tube W β E.psiLeLowPart := ⟨R, hR, hc⟩
    rw [(tube_psiLeLowPart_psiGeHighPart_eq k K D X W β hX hF E).1] at hw
    exact hw.2
  have hI₀ : IsPrincipalAt (pullback W E.sumIdeal₀) R := by
    refine principal_gluingIdeal_of_negLogIdealNorm_le_n hW hβ hva.1 hOW E.gluingExponent hJ'0 hd₀ hn₀ hRa (hva.2.2.1 R hRa) (up _ p2) ?_
    intro w hc
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'0 _) hd₀, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJ'0]
    have e1 := (hval w).1
    have e2 := (E.mirrorGluingConstants.2.2.2.2 w).1
    have hm : (3 : ℝ) / 5 ≤ max 0 (19/5 - E.pairData.ψ w) := le_max_of_le_right (by linarith [hψ w hc])
    have hC : (0 : ℝ) ≤ ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at e1 hC
    nlinarith
  have hI₁ : IsPrincipalAt (pullback W E.sumIdeal₁) R := by
    refine principal_gluingIdeal_of_negLogIdealNorm_n_le hW hβ hva.1 hOW E.gluingExponent hJ'1 hd₁ hn₁ hRa (up _ p3) ?_
    intro w hc
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'1 _) hd₁, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJ'1]
    have e1 := (hval w).2
    have hm : max 0 (E.pairData.ψ w - 16/5) = 0 := max_eq_left (by linarith [hψ w hc])
    rw [hm, mul_zero] at e1
    have := negLogIdealNorm_nonneg_of_isFrameSupportedIdeal hW hβ hJ'1 w
    nlinarith
  exact principal_pull_Jst_of_factors hW hRW hRl hdW hI₀ hI₁ (up _ p1) (up _ p2) (up _ p3) (up _ p4)

theorem principal_pull_Jst_on_psiGeHighPart {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) : ∀ R ∈ E.psiGeHighPart, IsPrincipalAt (pullback W E.gluingIdeal) R := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hn₀, hd₀, hn₁, hd₁, hpr, hval, -⟩ := (gluingIdealsExist k K D X W β hX hF).2 E
  have hJ'0 := E.side.secondBlowupOpenInModel.1
  have hJ'1 := E.mirrorSide.secondBlowupOpenInModel.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ'1.1
  have hSig : E.mirrorSide.secondBlowupGlued ⊆ normalizedBlowup W E.mirrorSide.secondModelIdeal := E.mirrorSide.secondBlowupOpenInModel.2.1.1
  have hOW : LiesOver (normalizedBlowup W E.mirrorSide.secondModelIdeal) W := hva.2.1.1
  have hv₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW E.mirrorSide.pairData.isFrameSupportedIdeal_isStructure₀.1.1
  have hV : E.mirrorSide.pairData.structureSpace₀ = E.pairData.structureSpace₁ := E.isMirror.2.2.2.2.1
  intro R hR
  have hRS : R ∈ E.mirrorSide.secondBlowupGlued := hR.1
  have hRa : R ∈ normalizedBlowup W E.mirrorSide.secondModelIdeal := hSig hRS
  have hRl : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hva.1 hRa
  obtain ⟨RW, hRW, hdW⟩ := hOW R hRa
  obtain ⟨R₀, hR₀, hd0⟩ := sig0_over_structureSpace₀ E.mirrorSide R hRS
  have hR₀W : R₀ ∈ normalizedBlowup W E.mirrorSide.pairData.modelIdeal₀ := E.mirrorSide.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀
  have up : ∀ J : IdealSheaf k K, IsPrincipalAt (pullback W J) R₀ → IsPrincipalAt (pullback W J) R := fun J h =>
    principal_pull_of_dominates hW hv₀.1 hv₀.2.1.1 hR₀W hRl hd0 h
  obtain ⟨p1, p2, p3, p4⟩ := hpr R₀ (Or.inr (hV ▸ hR₀))
  have hψ : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → 19/5 ≤ E.pairData.ψ w := fun w hc => by
    have hw : w ∈ tube W β E.psiGeHighPart := ⟨R, hR, hc⟩
    rw [(tube_psiLeLowPart_psiGeHighPart_eq k K D X W β hX hF E).2] at hw
    exact hw.2
  have hI₁ : IsPrincipalAt (pullback W E.sumIdeal₁) R := by
    refine principal_gluingIdeal_of_negLogIdealNorm_le_n hW hβ hva.1 hOW E.gluingExponent hJ'1 hd₁ hn₁ hRa (hva.2.2.1 R hRa) (up _ p4) ?_
    intro w hc
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'1 _) hd₁, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJ'1]
    have e1 := (hval w).2
    have e2 := (E.mirrorGluingConstants.2.2.2.2 w).2
    have hm : (3 : ℝ) / 5 ≤ max 0 (E.pairData.ψ w - 16/5) := le_max_of_le_right (by linarith [hψ w hc])
    have hC : (0 : ℝ) ≤ ((E.gluingExponent * E.modelIdealValBound : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at e1 hC
    nlinarith
  have hI₀ : IsPrincipalAt (pullback W E.sumIdeal₀) R := by
    refine principal_gluingIdeal_of_negLogIdealNorm_n_le hW hβ hva.1 hOW E.gluingExponent hJ'0 hd₀ hn₀ hRa (up _ p1) ?_
    intro w hc
    rw [FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ'0 _) hd₀, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hJ'0]
    have e1 := (hval w).1
    have hm : max 0 (19/5 - E.pairData.ψ w) = 0 := max_eq_left (by linarith [hψ w hc])
    rw [hm, mul_zero] at e1
    have := negLogIdealNorm_nonneg_of_isFrameSupportedIdeal hW hβ hJ'0 w
    have hN'0 : (0 : ℝ) ≤ E.gluingExponent := Nat.cast_nonneg _
    nlinarith
  exact principal_pull_Jst_of_factors hW hRW hRl hdW hI₀ hI₁ (up _ p1) (up _ p2) (up _ p3) (up _ p4)

end

theorem psiLeLowPart_psiGeHighPart_over_Wst_centres_eq : ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (X W : Model k K) (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ E : GluingTwoSidedData D X W β,
      (LiesOver E.psiLeLowPart E.gluedModel ∧
        ∀ w ∈ tube W β E.psiLeLowPart, ∀ R ∈ E.psiLeLowPart, ∀ R' ∈ E.gluedModel, w.pt.HasCenter R → w.pt.HasCenter R' → R = R') ∧
      (LiesOver E.psiGeHighPart E.gluedModel ∧
        ∀ w ∈ tube W β E.psiGeHighPart, ∀ R ∈ E.psiGeHighPart, ∀ R' ∈ E.gluedModel, w.pt.HasCenter R → w.pt.HasCenter R' → R = R') := by
  intro k K _ _ _ _ D X W β hX hF E
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hJst := ((gluingIdealsExist k K D X W β hX hF).2 E).2.2.2.2.2.2
  have ht := tube_psiLeLowPart_psiGeHighPart_eq k K D X W β hX hF E
  have hi := gluedModel_dominates_sides k K D X W β hX hF E
  obtain ⟨o0, e0⟩ := over_blowup_and_centre_eq_of_principal hW hJst.1 E.side.secondBlowupOpenInModel.1.1
    (by intro R hR; exact E.side.secondBlowupOpenInModel.2.1.1 hR.1) (principal_pull_Jst_on_psiLeLowPart hX hF E)
  obtain ⟨o1, e1⟩ := over_blowup_and_centre_eq_of_principal hW hJst.1 E.mirrorSide.secondBlowupOpenInModel.1.1
    (by intro R hR; exact E.mirrorSide.secondBlowupOpenInModel.2.1.1 hR.1) (principal_pull_Jst_on_psiGeHighPart hX hF E)
  refine ⟨⟨o0, fun w hw R hR R' hR' hc hc' => e0 w.pt R R' hR hR' hc hc' ?_⟩,
    ⟨o1, fun w hw R hR R' hR' hc hc' => e1 w.pt R R' hR hR' hc hc' ?_⟩⟩
  · have hw' := hw
    rw [ht.1] at hw'
    have h2 : E.pairData.ψ w ≤ 16/5 := hw'.2
    exact (hi w R' hR' hc').1 (by linarith)
  · have hw' := hw
    rw [ht.2] at hw'
    have h2 : 19/5 ≤ E.pairData.ψ w := hw'.2
    exact (hi w R' hR' hc').2 (by linarith)

end Foliation.Curves.GlobalStep
