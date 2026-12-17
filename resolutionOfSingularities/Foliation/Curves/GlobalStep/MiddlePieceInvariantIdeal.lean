import Foliation.Curves.GlobalStep.MiddlePieceOpenInBothSides

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem isFrameSupportedIdeal_sumIdeal₀_sumIdeal₁ {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) :
    IsFrameSupportedIdeal W β E.sumIdeal₀ ∧ IsFrameSupportedIdeal W β E.sumIdeal₁ ∧ IsFrameSupportedIdeal W β (mulIdeal E.sumIdeal₀ E.sumIdeal₁) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  obtain ⟨hn₀, hd₀, hn₁, hd₁, -, -, -⟩ := (gluingIdealsExist k K D X W β hX hF).2 E
  have h0 : IsFrameSupportedIdeal W β E.sumIdeal₀ := FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW E.side.secondBlowupOpenInModel.1 _) hd₀) hn₀
  have h1 : IsFrameSupportedIdeal W β E.sumIdeal₁ := FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW E.mirrorSide.secondBlowupOpenInModel.1 _) hd₁) hn₁
  exact ⟨h0, h1, FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW h0 h1⟩

theorem isInvariant_pull_sumIdeal₀_mul_sumIdeal₁_on_middlePart (hL1 : InvariantIdealBasicProperties.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
    (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) :
    IsPrincipalizingBlowupModel D X E.side.divisorData.blowupData.mergeModel ∧ IsPreGood D X E.side.divisorData.blowupData.mergeModel E.middlePart ∧
    IsCosupportedInNonGoodLocus D X E.middlePart (pullback W (mulIdeal E.sumIdeal₀ E.sumIdeal₁)) ∧
    IsInvariantIdeal D X E.side.divisorData.blowupData.mergeModel E.middlePart (pullback W (mulIdeal E.sumIdeal₀ E.sumIdeal₁)) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  obtain ⟨hn₀, hd₀, hn₁, hd₁, hpr, -, -⟩ := (gluingIdealsExist k K D X W β hX hF).2 E
  have hJ'0 := E.side.secondBlowupOpenInModel.1
  have hJ'1 := E.mirrorSide.secondBlowupOpenInModel.1
  obtain ⟨hI₀B, hI₁B, hIB⟩ := isFrameSupportedIdeal_sumIdeal₀_sumIdeal₁ hX hF E
  obtain ⟨hBM, -, hV01pg, -⟩ := E.side.divisorData.blowupData.mergeBlowupPreGoodInModel
  have hW01 := Seeing.isFrameBlowupModel_isVariety_modif hW hBM
  obtain ⟨-, hO01o, hsub, hdom, -⟩ := middlePart_open_tube_eq hX hF E
  have hsig := middlePart_subset_Sig0_secondBlowup₁ hL7 hX hF E
  have hmod : IsPrincipalizingBlowupModel D X E.side.divisorData.blowupData.mergeModel := by
    obtain ⟨J, hJ, hWe⟩ := hBM
    rw [hWe]; exact isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF hJ
  have hpg : IsPreGood D X E.side.divisorData.blowupData.mergeModel E.middlePart := isPreGood_of_open_subset hV01pg hO01o (fun R hR => (hsub hR).1)
  have hO01W : LiesOver E.middlePart W := fun R hR => hW01.2.1 R (hO01o.1 hR)
  have hL := hL1 k K D X E.side.divisorData.blowupData.mergeModel E.middlePart hX hmod hpg
  have hZ : ∀ J : IdealSheaf k K, IsFrameSupportedIdeal W β J → IsCosupportedInNonGoodLocus D X E.middlePart (pullback W J) := fun J hJ => by
    have hp := (ChartProperties.idealSheafAxioms k).pull_idl hW (Seeing.isOpenIn_self_of_isOpenIn hO01o) hO01W hJ.1
    exact isCosupportedInNonGoodLocus_of_isOpenIn_of_isCosupportedIn_pull hX hF hW01.1 hW01.2.1 hO01o hp.1 (hp.2.1 β hJ.2)
  have hv₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW E.pairData.isFrameSupportedIdeal_isStructure₀.1.1
  have hva := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ'0.1
  have hvb := (ChartProperties.normalizedBlowupChartDescription k).var hW hJ'1.1

  have hpt : ∀ R ∈ E.middlePart, IsLocalSubalgebra R ∧ (∃ RW ∈ W, Dominates R RW) ∧ IsPrincipalAt (pullback W E.side.secondModelIdeal) R ∧
      IsPrincipalAt (pullback W E.mirrorSide.secondModelIdeal) R ∧ IsPrincipalAt (pullback W E.numIdeal₀) R ∧ IsPrincipalAt (pullback W E.denIdeal₀) R ∧
      IsPrincipalAt (pullback W E.numIdeal₁) R ∧ IsPrincipalAt (pullback W E.denIdeal₁) R := by
    intro R hR
    obtain ⟨hRl, R₀, hR₀, hd0⟩ := hdom R (hsub hR)
    have up : ∀ J : IdealSheaf k K, IsPrincipalAt (pullback W J) R₀ → IsPrincipalAt (pullback W J) R := fun J h =>
      principal_pull_of_dominates hW hv₀.1 hv₀.2.1.1 (E.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hR₀) hRl hd0 h
    obtain ⟨p1, p2, p3, p4⟩ := hpr R₀ (Or.inl hR₀)
    exact ⟨hRl, hO01W R hR, hva.2.2.1 R (E.side.secondBlowupOpenInModel.2.1.1 (hsig R hR).1),
      hvb.2.2.1 R (E.mirrorSide.secondBlowupOpenInModel.2.1.1 (hsig R hR).2), up _ p1, up _ p2, up _ p3, up _ p4⟩

  have hinvI : ∀ (J' d n : IdealSheaf k K), IsFrameSupportedIdeal W β J' → IsFrameSupportedIdeal W β d → IsFrameSupportedIdeal W β n →
      (∀ R ∈ E.middlePart, IsPrincipalAt (pullback W J') R) → (∀ R ∈ E.middlePart, IsPrincipalAt (pullback W d) R) →
      (∀ R ∈ E.middlePart, IsPrincipalAt (pullback W n) R) →
      IsInvariantIdeal D X E.side.divisorData.blowupData.mergeModel E.middlePart (pullback W (addIdeal (mulIdeal (powIdeal J' E.gluingExponent) d) n)) := by
    intro J' d n hJ' hd hn pJ' pd pn
    have hXB : IsFrameSupportedIdeal W β (mulIdeal (powIdeal J' E.gluingExponent) d) := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hJ' _) hd
    have iX := hL.2.1 _ (hZ _ hXB) (fun R hR => by
      obtain ⟨hRl, ⟨RW, hRW, hdW⟩, -⟩ := hpt R hR
      exact principal_pull_mulIdeal_of_dominates hW hRW hRl hdW (principal_pull_powIdeal_of_dominates hW hRW hRl hdW (pJ' R hR) _) (pd R hR))
    have iN := hL.2.1 _ (hZ _ hn) pn
    refine isInvariant_congr_on_points (hL.2.2 _ _ (hZ _ hXB) (hZ _ hn) iX iN).1 (fun R hR => ?_)
    obtain ⟨hRl, ⟨RW, hRW, hdW⟩, -⟩ := hpt R hR
    exact ((ChartProperties.idealSheafAxioms k).pull_ops hW hRl ⟨RW, hRW, hdW⟩).2.1.symm
  have i0 := hinvI _ _ _ hJ'0 hd₀ hn₀ (fun R hR => (hpt R hR).2.2.1) (fun R hR => (hpt R hR).2.2.2.2.2.1)
    (fun R hR => (hpt R hR).2.2.2.2.1)
  have i1 := hinvI _ _ _ hJ'1 hd₁ hn₁ (fun R hR => (hpt R hR).2.2.2.1) (fun R hR => (hpt R hR).2.2.2.2.2.2.2)
    (fun R hR => (hpt R hR).2.2.2.2.2.2.1)
  refine ⟨hmod, hpg, hZ _ hIB, isInvariant_congr_on_points (hL.2.2 _ _ (hZ _ hI₀B) (hZ _ hI₁B) i0 i1).2 (fun R hR => ?_)⟩
  obtain ⟨hRl, ⟨RW, hRW, hdW⟩, -⟩ := hpt R hR
  exact ((ChartProperties.idealSheafAxioms k).pull_ops hW hRl ⟨RW, hRW, hdW⟩).1.symm

end

end Foliation.Curves.GlobalStep
