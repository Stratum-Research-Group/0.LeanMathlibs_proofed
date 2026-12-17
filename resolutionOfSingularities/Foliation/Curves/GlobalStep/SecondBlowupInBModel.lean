import Foliation.Curves.GlobalStep.SecondBlowupCentreIdeal

namespace Foliation.Curves.GlobalStep.GluingDivisorData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section stage3
variable {k K : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β)
include hX hF

theorem vle_one_subset_nbl_secondBlowupCentre (h4 : BracketPushforwardIntegralClosureBound.{u}) (m' : ℕ) : G.blowupData.pairData.psiLePart 1 ⊆ normalizedBlowup G.centreBlowup (G.secondBlowupCentre m') := by
  intro R hR
  have hR' : R ∈ G.blowupData.pairData.chiOrPsiLeOnePart := Or.inr hR
  have hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty := ⟨R, hR'⟩
  have hV := isVariety_V₀' hX hF G hne
  have hP := isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF G
  have h1 : ∀ c : IdealSheaf k K, (∀ R₁ ∈ G.blowupData.pairData.chiNonnegPart₀ ∩ G.blowupData.pairData.psiLePart 1, (1 : K) ∈ c R₁) →
      (1 : K) ∈ extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ c R := by
    intro c hc
    unfold extendByUnitIdeal; split_ifs with h
    · exact hc R ⟨h, hR⟩
    · exact R.one_mem
  have hPR : (1 : K) ∈ mulIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) R :=
    Submodule.subset_span ⟨1, h1 _ (fun R₁ h => one_mem_firstCentreIdeal_of_mem_Vle_one hX hF G h.2), 1, h1 _ (fun R₁ h => one_mem_secondCentreIdeal_of_mem_Vle_one hX hF G h.2),
      (one_mul 1).symm⟩
  have hRS : R ∈ G.centreBlowup := ((ChartProperties.normalizedBlowupChartDescription k).of_princ hV hP hR').2 ⟨1, eq_spanIn_one_of_one_mem (isOpenIn_self hV) hP hR' hPR⟩
  have hS := isVariety_Sig' hX hF G hne
  exact ((ChartProperties.normalizedBlowupChartDescription k).of_princ hS (isCoherentIdeal_secondBlowupCentre hX hF G h4 m') hRS).2
    ⟨1, eq_spanIn_one_of_one_mem (isOpenIn_self hS) (isCoherentIdeal_secondBlowupCentre hX hF G h4 m') hRS (one_mem_secondBlowupCentre_of_over_Vle_one hX hF G m' hRS ⟨R, hR, Seeing.dominates_refl R⟩)⟩

theorem sig0_eq_nbl_secondBlowupCentre (h4 : BracketPushforwardIntegralClosureBound.{u}) (m' : ℕ) : G.secondBlowupGlued m' = normalizedBlowup G.centreBlowup (G.secondBlowupCentre m') :=
  Set.union_eq_left.2 (vle_one_subset_nbl_secondBlowupCentre hX hF G h4 m')

theorem exists_secondBlowupOpenInModel (h4 : BracketPushforwardIntegralClosureBound.{u}) (m' : ℕ) : ∃ J'₀ : IdealSheaf k K, G.SecondBlowupOpenInModel m' J'₀ := by
  have hW := isVariety_base hX hF
  have hβ : IsCoherentIdeal W β := hF.2.1
  by_cases hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty
  swap
  · have h0 : G.blowupData.pairData.chiOrPsiLeOnePart = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hS0 : G.secondBlowupGlued m' = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro R hR
      obtain ⟨R₀, hR₀, -⟩ := sig0_over_V₀' G m' R hR
      rw [h0] at hR₀; exact hR₀
    refine ⟨β, isFrameSupportedIdeal_self hW hβ, ?_, ?_⟩
    · rw [hS0]; exact ⟨Set.empty_subset _, fun R hR => hR.elim⟩
    · rw [hS0, h0]
  unfold SecondBlowupOpenInModel
  rw [sig0_eq_nbl_secondBlowupCentre hX hF G h4 m']
  have hV := isVariety_V₀' hX hF G hne
  have hS := isVariety_Sig' hX hF G hne
  have hW₀ := isVariety_normalizedBlowup₀ hX hF G.blowupData.pairData
  have hJ₀ : IsFrameSupportedIdeal W β G.blowupData.pairData.modelIdeal₀ := G.blowupData.pairData.isFrameSupportedIdeal_isStructure₀.1
  obtain ⟨dd₀, h1⟩ := idealExtensionFromOpenToBModel k K D X W β hX hF G.blowupData.pairData.modelIdeal₀ hJ₀ G.blowupData.pairData.chiOrPsiLeOnePart (isOpenIn_V₀' hX hF G.blowupData.pairData) _
    (isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF G) (isCosupportedIn_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF G)
  obtain ⟨hB1, -, heq1, hopen1, -, -⟩ := h1 dd₀ le_rfl
  set J₁ := mulIdeal G.blowupData.pairData.modelIdeal₀ (extendByClosure (normalizedBlowup W G.blowupData.pairData.modelIdeal₀) (mulIdeal (powIdeal (pullback W G.blowupData.pairData.modelIdeal₀) dd₀)
    (extendByClosure G.blowupData.pairData.chiOrPsiLeOnePart (mulIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal))))) with hJ₁def
  have hJ₁ : IsFrameSupportedIdeal W β J₁ := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJ₀ hB1
  obtain ⟨dd₁, h2⟩ := idealExtensionFromOpenToBModel k K D X W β hX hF J₁ hJ₁ G.centreBlowup hopen1 (G.secondBlowupCentre m') (isCoherentIdeal_secondBlowupCentre hX hF G h4 m')
    (isCosupportedIn_secondBlowupCentre hX hF G m')
  obtain ⟨hB2, -, heq2, hopen2, -, -⟩ := h2 dd₁ le_rfl
  set J₂ := mulIdeal J₁ (extendByClosure (normalizedBlowup W J₁) (mulIdeal (powIdeal (pullback W J₁) dd₁) (extendByClosure G.centreBlowup (G.secondBlowupCentre m')))) with hJ₂def
  have hJ₂ : IsFrameSupportedIdeal W β J₂ := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJ₁ hB2
  refine ⟨J₂, hJ₂, hopen2, ?_⟩
  apply le_antisymm
  · rintro w ⟨R, hR, hc⟩
    obtain ⟨R₁, hR₁, hd₁⟩ := over_nbl_self _ _ R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := over_nbl_self _ _ R₁ hR₁
    exact ⟨R₀, hR₀, centre_of_dominates (centre_of_dominates hc hd₁) hd₀⟩
  · rintro w ⟨R₀, hR₀, hc₀⟩
    have hW₁ : IsNormalVariety (normalizedBlowup W J₁) := (isFrameBlowupModel_isVariety_modif hW ⟨J₁, hJ₁, rfl⟩).1
    obtain ⟨Rs, hRs, hcs⟩ := FrameOfVariety.exists_centre_on_model hW hβ (FrameOfVariety.isModel_nbl hW hβ hJ₂) w
    rw [← heq2] at hRs
    obtain ⟨R₁, hR₁, hd₁⟩ := over_nbl_self _ _ Rs hRs
    have hR₁' := hR₁
    rw [← heq1] at hR₁'
    obtain ⟨R₀', hR₀', hd₀⟩ := over_nbl_self _ _ R₁ hR₁'
    have hc₁ : w.pt.HasCenter R₁ := centre_of_dominates hcs hd₁
    have hc₀' : w.pt.HasCenter R₀' := centre_of_dominates hc₁ hd₀
    have heq : R₀' = R₀ := (ChartProperties.valuationPointAxioms k).cen_uniq hW₀ hR₀' ((isOpenIn_V₀' hX hF G.blowupData.pairData).1 hR₀) hc₀' hc₀

    have hcg1 := (ChartProperties.closureExtensionProperties k) hW₀ hV (isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF G)
    have hres1 := ((ChartProperties.normalizedBlowupChartDescription k).res hW₀ hcg1.1 (isOpenIn_V₀' hX hF G.blowupData.pairData)).1
    have hcong1 : normalizedBlowup G.blowupData.pairData.chiOrPsiLeOnePart (extendByClosure G.blowupData.pairData.chiOrPsiLeOnePart (mulIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal)))
        = G.centreBlowup := (ChartProperties.normalizedBlowupChartDescription k).congr hcg1.2.1
    have hR₁S : R₁ ∈ G.centreBlowup := by
      rw [← hcong1, hres1]; exact ⟨hR₁', R₀, hR₀, heq ▸ hd₀⟩

    have hcg2 := (ChartProperties.closureExtensionProperties k) hW₁ hS (isCoherentIdeal_secondBlowupCentre hX hF G h4 m')
    have hres2 := ((ChartProperties.normalizedBlowupChartDescription k).res hW₁ hcg2.1 hopen1).1
    have hcong2 : normalizedBlowup G.centreBlowup (extendByClosure G.centreBlowup (G.secondBlowupCentre m')) = normalizedBlowup G.centreBlowup (G.secondBlowupCentre m') := (ChartProperties.normalizedBlowupChartDescription k).congr hcg2.2.1
    have key : normalizedBlowup G.centreBlowup (extendByClosure G.centreBlowup (G.secondBlowupCentre m')) =
        {R' | R' ∈ normalizedBlowup (normalizedBlowup W J₁) (extendByClosure G.centreBlowup (G.secondBlowupCentre m')) ∧ ∃ R ∈ G.centreBlowup, Dominates R' R} := hres2
    refine ⟨Rs, ?_, hcs⟩
    rw [← hcong2, key]
    exact ⟨hRs, R₁, hR₁S, hd₁⟩

end stage3

end Foliation.Curves.GlobalStep.GluingDivisorData

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep GluingDivisorData

universe u

theorem secondBlowupOpenInBModelSameTube_of_bracketPushforwardIntegralClosureBound' (h4 : BracketPushforwardIntegralClosureBound.{u}) : SecondBlowupOpenInBModelSameTube.{u} := by
  intro k K _ _ _ _ D X W β hX hF G m' _
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  exact ⟨⟨isCoherentIdeal_firstCentreIdeal G, isCoherentIdeal_secondCentreIdeal G, isCoherentIdeal_secondBlowupCentre hX hF G h4 m', isCosupportedIn_firstCentreIdeal hX hF G, isCosupportedIn_secondCentreIdeal hX hF G, isCosupportedIn_secondBlowupCentre hX hF G m'⟩,
    fun R hR => ⟨one_mem_firstCentreIdeal_of_mem_Vle_one hX hF G hR.2, one_mem_secondCentreIdeal_of_mem_Vle_one hX hF G hR.2⟩, fun R hR h => one_mem_secondBlowupCentre_of_over_Vle_one hX hF G m' hR h,
    sig0_over_V₀' G m', exists_secondBlowupOpenInModel hX hF G h4 m'⟩

end Foliation.Curves.GlobalStep
