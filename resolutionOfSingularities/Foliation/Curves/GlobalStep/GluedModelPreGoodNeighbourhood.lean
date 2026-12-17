import Foliation.Curves.GlobalStep.MiddleBlowupPreGoodOverGlued
import Foliation.Curves.GlobalStep.UnionOfPreGoodOpens
import Foliation.Curves.GlobalStep.PhiAndLocalEquations

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section

section gen
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem exists_open_nhd_subset_of_over {Y O W' : Model k K} (hO : IsOpenSubspace O Y) (hW' : IsNormalVariety W')
    (hOW : LiesOver O W') {y : Subalgebra k K} (hyO : y ∈ O) (hyW : y ∈ W') :
    ∃ U : Model k K, IsOpenSubspace U W' ∧ y ∈ U ∧ U ⊆ O := by
  obtain ⟨B, hB, hyB, hBO⟩ := hO.2 y hyO
  obtain ⟨A, hA, hyA, hAW⟩ := (ChartProperties.normalVarietyProperties k).pt hW' hyW
  obtain ⟨T, hTB⟩ := hB.1
  have hBy : B ≤ y := GluingDivisorData.le_of_mem_spec hyB
  have hTy : (T : Set K) ⊆ y := fun x hx => hBy (hTB ▸ Algebra.subset_adjoin hx)
  obtain ⟨f, hfA, hfu, hTf'⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hyA (Finset.finite_toSet T) hTy
  have hf0 : f ≠ 0 := hfu.2.1
  obtain ⟨hAf, hspec⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hf0
  have hBAf : B ≤ away A f := by rw [← hTB]; exact Algebra.adjoin_le hTf'
  refine ⟨spec (away A f), ⟨fun R hR => ?_, fun R hR => ⟨away A f, hAf, hR, subset_rfl⟩⟩, ?_, fun R hR => ?_⟩
  · rw [hspec] at hR; exact hAW hR.1
  · rw [hspec]; exact ⟨hyA, hfu⟩
  · have hRW : R ∈ W' := by rw [hspec] at hR; exact hAW hR.1
    have hRl : IsLocalSubalgebra R := GluingDivisorData.isLocalSubalgebra_of_mem_spec hR
    have hBR : B ≤ R := le_trans hBAf (GluingDivisorData.le_of_mem_spec hR)
    obtain ⟨R₀, ⟨hR₀B, hd⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hRl hBR
    have hR₀O : R₀ ∈ O := hBO hR₀B
    obtain ⟨R₁, hR₁, hd₁⟩ := hOW R₀ hR₀O
    have e : R = R₁ := (ChartProperties.normalVarietyProperties k).dom_eq hW' hRW hR₁ hRl (Seeing.dominates_refl R) (Seeing.dominates_trans hd hd₁)
    have hle : R ≤ R₀ := by rw [e]; exact hd₁.1
    rw [le_antisymm hle hd.1]; exact hR₀O

end gen

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_preGood_open_Wst_of_mem {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X)
    (hF : IsFrame D X W β) (E : GluingTwoSidedData D X W β) {Y O : Model k K} (hYB : IsFrameBlowupModel W β Y) (hO : IsOpenSubspace O Y)
    (hpg : IsPreGood D X Y O) (hOW : LiesOver O E.gluedModel) {y : Subalgebra k K} (hyO : y ∈ O) (hyW : y ∈ E.gluedModel) :
    ∃ U : Model k K, IsPreGood D X E.gluedModel U ∧ y ∈ U := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hJst := ((gluingIdealsExist k K D X W β hX hF).2 E).2.2.2.2.2.2
  have hWv : IsNormalVariety E.gluedModel := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJst.1).1
  obtain ⟨U, hU, hyU, hUO⟩ := exists_open_nhd_subset_of_over hO hWv hOW hyO hyW
  have hUY : IsOpenSubspace U Y := ⟨hUO.trans hO.1, hU.2⟩
  have hmY : IsPrincipalizingBlowupModel D X Y := by obtain ⟨J, hJ, rfl⟩ := hYB; exact isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF hJ
  have hmW : IsPrincipalizingBlowupModel D X E.gluedModel := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF hJst
  refine ⟨U, ?_, hyU⟩
  exact (preGoodIndependentOfModel k K D X Y E.gluedModel U hX.1 hmY hmW hUY hU).1 (isPreGood_of_open_subset hpg hUY hUO)

theorem exists_preGood_Wst_nhd_and_structure (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) (hL1 : InvariantIdealBasicProperties.{u}) (hP1 : BlowupOfInvariantIdealPreGood.{u})
    {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K} (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β)
    (E : GluingTwoSidedData D X W β) :
    (∃ Vst : Model k K, IsPreGood D X E.gluedModel Vst ∧ E.coveredSet ⊆ tube W β Vst) ∧
      ∃ Vst : Model k K, IsPreGoodStructureNear D X W β E.pairData.compactUnion E.gluedModel Vst := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety W := isVariety_of_isPrincipalizingBlowupModel hX.1 hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  have hJst := ((gluingIdealsExist k K D X W β hX hF).2 E).2.2.2.2.2.2
  have hWst : IsFrameBlowupModel W β E.gluedModel := ⟨E.gluingIdeal, hJst, rfl⟩
  have hmW : IsPrincipalizingBlowupModel D X E.gluedModel := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF hJst

  let ι : Type u := {U : Model k K // IsPreGood D X E.gluedModel U}
  let Vst : Model k K := ⋃ i : ι, i.1
  have hVst : IsPreGood D X E.gluedModel Vst := preGoodUnion k K D X E.gluedModel hX.1 hmW ι (fun i => i.1) (fun i => i.2)
  have hsubV : ∀ U : Model k K, IsPreGood D X E.gluedModel U → U ⊆ Vst := fun U hU =>
    Set.subset_iUnion (fun i : ι => i.1) ⟨U, hU⟩

  have hcen : ∀ w : AnalyticFrameLocus W β, ∃ R ∈ E.gluedModel, w.pt.HasCenter R := fun w => FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ hWst) w
  have step : ∀ {Y O : Model k K}, IsFrameBlowupModel W β Y → IsOpenSubspace O Y → IsPreGood D X Y O → LiesOver O E.gluedModel →
      (∀ w ∈ tube W β O, ∀ R ∈ O, ∀ R' ∈ E.gluedModel, w.pt.HasCenter R → w.pt.HasCenter R' → R = R') →
      tube W β O ⊆ tube W β Vst := by
    intro Y O hYB hO hpg hOW heq w hw
    obtain ⟨R, hR, hc⟩ := hw
    obtain ⟨R', hR', hc'⟩ := hcen w
    have e := heq w ⟨R, hR, hc⟩ R hR R' hR' hc hc'
    obtain ⟨U, hU, hyU⟩ := exists_preGood_open_Wst_of_mem hX hF E hYB hO hpg hOW hR (e ▸ hR')
    exact ⟨R, hsubV U hU hyU, hc⟩

  obtain ⟨⟨o0, e0⟩, ⟨o1, e1⟩⟩ := psiLeLowPart_psiGeHighPart_over_Wst_centres_eq k K D X W β hX hF E
  have hss : ∀ G : GluingSecondBlowupData D X W β, ∀ {p p' : IdealQuotientPresentation k K}, SeesPresentationStrongly W β G.pairData.structureSpace₀ p p' →
      SeesPresentationStrongly W β G.secondBlowupGlued p p' := fun G p p' hs => by
    have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW G.secondBlowupOpenInModel.1.1
    have hv₀ := (ChartProperties.normalizedBlowupChartDescription k).var hW G.pairData.isFrameSupportedIdeal_isStructure₀.1.1
    exact seesPresentationStrongly_of_forall_dominates hW hv₀.1 hv₀.2.1.1 G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1 hs
      (fun R hR => ⟨Seeing.isLocalSubalgebra_of_mem_isVariety hv.1 (G.secondBlowupOpenInModel.2.1.1 hR), sig0_over_structureSpace₀ G R hR⟩)
  have hq16 : (16/5 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.2.2.2.1
  have hq19 : (19/5 : ℚ) ∈ psiThresholds := used_values_mem_psiThresholds.2.2.2.2.2.2
  have t0 : tube W β E.psiLeLowPart ⊆ tube W β Vst := by
    have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW E.side.secondBlowupOpenInModel.1.1
    have hs := GluingDivisorData.sees_neg (hss E.side (E.pairData.seeψ₀ _ hq16)).1
    have hO : IsOpenSubspace E.psiLeLowPart (normalizedBlowup W E.side.secondModelIdeal) :=
      GluingDivisorData.isOpenIn_posPart hW hv.1 hv.2.1.1 E.side.secondBlowupOpenInModel.2.1 hs
    exact step ⟨_, E.side.secondBlowupOpenInModel.1, rfl⟩ hO
      (isPreGood_of_open_subset (hL6 k K D X W β hX hF E.side).1 hO (fun R hR => hR.1)) o0 e0
  have t1 : tube W β E.psiGeHighPart ⊆ tube W β Vst := by
    have hv := (ChartProperties.normalizedBlowupChartDescription k).var hW E.mirrorSide.secondBlowupOpenInModel.1.1
    have hV : E.mirrorSide.pairData.structureSpace₀ = E.pairData.structureSpace₁ := E.isMirror.2.2.2.2.1
    have hs0 : SeesPresentationStrongly W β E.mirrorSide.pairData.structureSpace₀ (E.pairData.pψ (19/5)) (E.pairData.pψm (19/5)) := by
      rw [hV]; exact E.pairData.seeψ₁ _ hq19
    have hs := (hss E.mirrorSide hs0).1
    have hO : IsOpenSubspace E.psiGeHighPart (normalizedBlowup W E.mirrorSide.secondModelIdeal) :=
      GluingDivisorData.isOpenIn_posPart hW hv.1 hv.2.1.1 E.mirrorSide.secondBlowupOpenInModel.2.1 hs
    exact step ⟨_, E.mirrorSide.secondBlowupOpenInModel.1, rfl⟩ hO
      (isPreGood_of_open_subset (hL6 k K D X W β hX hF E.mirrorSide).1 hO (fun R hR => hR.1)) o1 e1
  have t01 : tube W β E.middlePart ⊆ tube W β Vst := by
    obtain ⟨W'', hW'', hOo, hpg, ht⟩ := ost_preGood_open_in_bModel hP1 hL1 hL7 hX hF E
    obtain ⟨ov, eq⟩ := ost_over_Wst_centres_eq hL1 hL7 hX hF E
    rw [← ht]
    exact step hW'' hOo hpg ov (fun w hw R hR R' hR' hc hc' => eq w (ht ▸ hw) R hR R' hR' hc hc')
  have hNN : E.coveredSet ⊆ tube W β Vst := by
    have ht := tube_psiLeLowPart_psiGeHighPart_eq k K D X W β hX hF E
    have ht01 := (middlePart_open_tube_eq hX hF E).2.2.2.2
    rintro w ((h | h) | h)
    · exact t0 (by rw [ht.1]; exact h)
    · exact t01 (by rw [ht01]; exact h)
    · exact t1 (by rw [ht.2]; exact h)
  refine ⟨⟨Vst, hVst, hNN⟩, Vst, hWst, hVst, ?_⟩
  exact Filter.mem_of_superset (coveredSet_mem_nhdsSet_Kc k K D X W β hX hF E) hNN

end

theorem gluedModelIsStructure_of_secondBlowup_invariantBlowup (hL6 : SecondBlowupPreGoodDeltaSubEta.{u}) (hL7 : SecondBlowupAgreesWithJoinInMiddle.{u}) (hL1 : InvariantIdealBasicProperties.{u}) (hP1 : BlowupOfInvariantIdealPreGood.{u}) : GluedModelIsStructure.{u} := by
  intro k K _ _ _ _ D X W β hX hF E
  have hii := psiLeLowPart_psiGeHighPart_over_Wst_centres_eq k K D X W β hX hF E
  have ht := tube_psiLeLowPart_psiGeHighPart_eq k K D X W β hX hF E
  obtain ⟨-, -, -, -, ht01⟩ := middlePart_open_tube_eq hX hF E
  obtain ⟨-, -, -, hinv⟩ := isInvariant_pull_sumIdeal₀_mul_sumIdeal₁_on_middlePart hL1 hL7 hX hF E
  obtain ⟨W'', hW'', hOo, hpg, -⟩ := ost_preGood_open_in_bModel hP1 hL1 hL7 hX hF E
  obtain ⟨ov, eq⟩ := ost_over_Wst_centres_eq hL1 hL7 hX hF E
  obtain ⟨hiv, hv⟩ := exists_preGood_Wst_nhd_and_structure hL6 hL7 hL1 hP1 hX hF E
  exact ⟨gluedModel_dominates_sides k K D X W β hX hF E, ⟨ht.1, hii.1⟩, ⟨ht.2, hii.2⟩, ⟨ht01, hinv, ⟨W'', hW'', hOo, hpg⟩, ov, eq⟩,
    hiv, coveredSet_mem_nhdsSet_Kc k K D X W β hX hF E, hv⟩

end Foliation.Curves.GlobalStep
