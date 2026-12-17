import Foliation.AllRanks.Global.ListedStructures.TauListOverMiddle
import Foliation.AllRanks.Global.ListedStructures.EffectiveListIdeals
import Foliation.Curves.GlobalStep.SecondBlowupBasics
import Foliation.Curves.GlobalStep.JoinOverNonnegLocus
import Foliation.AllRanks.Global.FieldCriterion.ListResolutionEmptyExtraList
import Foliation.Compat.Algebra.TrivialLogBlowup

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

theorem nbl_emptySpace {k K : Type u} [Field k] [Field K] [Algebra k K] (J : IdealSheaf k K) :
    normalizedBlowup (∅ : Model k K) J = ∅ := by
  ext R
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨R₀, hR₀, -⟩
  exact hR₀

section Main
variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem listResolutionExtendsForKummer_of (hL3 : FieldCriterion.ResolutionForLists K F X π) (hL4 : TauDataAdmissible K F X π (kummerResolutionRel K F X π)) (hD1 : UpperRegionListed K F X π)
    (hL3b : TauBlowupCompatible K F X π (kummerResolutionRel K F X π)) (hL11 : SecondStagePiecesListed K F X π (kummerResolutionRel K F X π))
    (hL2a : ListedPieceOfListLE K F X π) (hL3c : ListedPieceUnion K F X π) (hPG : ListedPieceIsPreGood K F X π) :
    ListResolutionExtends K F X π (kummerResolutionRel K F X π) (kummerListResolutionRel K F X π) := by
  intro hS ff G
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW : IsNormalVariety ff.model := ff.isNormalVariety
  have hβ : IsCoherentIdeal ff.model ff.β := FieldCriterion.frameReducedIdealIsIdeal_holds k E K F X π hS ff
  have hom := mem_invertibleLocus_of_mem_trivialLocus K F X π hL4 hS ff G.blowupChoice
  obtain ⟨hLP, hI, hC, hML, hME, -, hcτ1, -⟩ := hL4 hS ff G.blowupChoice
  have hData : FieldCriterion.ListedBlowupData K F X π ff G.blowupChoice.second.first.upperRegion G.blowupChoice.second.first.list₁ G.blowupChoice.tauIdeal G.blowupChoice.tauDivisorList := ⟨hLP, hI, hC, hML, hME⟩
  obtain ⟨p1, p2, p3, p4⟩ := listResolutionChoice_isListedPiece_isEffective_preimageModel_eq K F X π hL3 hL4 hD1 hS ff G
  obtain ⟨p5, p6⟩ := listResolutionListed_trailing K F X π hL3 hL4 hD1 hS ff G
  obtain ⟨CS, Sq, hK, hCP, hSq, hY, hL⟩ := G.isListResolution
  obtain ⟨-, hrest⟩ := hL3 hS ff _ _ _ _ hData
  obtain ⟨hii, -, -, hv⟩ := hrest CS hK hCP Sq hSq
  obtain ⟨hBne, hW₁, hO₁, hV₁W, hBM⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS G.blowupChoice.second.first
  obtain ⟨-, ⟨-, -, hOT₁, hLP₁, -⟩, heff₁⟩ := G.blowupChoice.second.first.listedStructure₁
  obtain ⟨hY₁V₁, htubeY₁, -, hLPY₁, hEffY₁, hY₁pV₁, hY₁9⟩ := hD1 hS ff G.blowupChoice.second.first
  have hV₁sub : G.blowupChoice.second.first.V₁ ⊆ normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁ := hV₁W.1
  have hY₁sub : G.blowupChoice.second.first.upperRegion ⊆ normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁ := fun R hR => hV₁W.1 (hY₁V₁.1 hR)
  have hY₁o : IsOpenSubspace G.blowupChoice.second.first.upperRegion (normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁) := ⟨hY₁sub, hY₁V₁.2⟩
  have hY₁po : IsOpenSubspace G.blowupChoice.second.first.upperRegionExtended (normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁) := ⟨fun R h => hV₁sub (hY₁pV₁.1 h), hY₁pV₁.2⟩
  have o9 : IsOpenSubspace (G.blowupChoice.second.first.psiGe₁ 9) (normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁) :=
    GluingBlowupData.isOpenIn_posPart hW hW₁ hO₁ hV₁W (G.blowupChoice.second.first.seeψ₁ 9 nine_mem_thresholdLevels).1
  have o9V : IsOpenSubspace (G.blowupChoice.second.first.psiGe₁ 9) G.blowupChoice.second.first.V₁ := ⟨fun R h => h.1, o9.2⟩
  have hiso := hii.2.2.2.1
  obtain ⟨a, haI, haC, -, ha1, hYa⟩ := hii.2.1
  have hSig1a : G.resolvedPiece = normalizedBlowup G.blowupChoice.second.first.upperRegion a := hY.trans hYa

  have hSig1Y : ∀ R ∈ G.resolvedPiece, IsLocalSubalgebra R ∧ ∃ R₁ ∈ G.blowupChoice.second.first.upperRegion, Dominates R R₁ := by
    intro R hR
    have hRs : R ∈ normalizedBlowup G.blowupChoice.tauBlowup G.blowupIdeal := G.blowupIdeal_spec.2.2.2 ▸ hR
    obtain ⟨R0, hR0, hd0⟩ := exists_dominates_of_mem_nbl hRs
    obtain ⟨R1, hR1, hd1⟩ := exists_dominates_of_mem_nbl (V := G.blowupChoice.second.first.upperRegion) (c := G.blowupChoice.tauIdeal) hR0
    exact ⟨ToricResolution.PrincipalMonomialIdeals.isLocalSubalgebra_of_mem_normalizedBlowup (ChartProperties.subalgebraSpectrumProperties k) hRs, R1, hR1, dominates_trans hd0 hd1⟩
  have hsep : ∀ {S R R₀ : Subalgebra k K}, IsLocalSubalgebra S → R ∈ normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁ → R₀ ∈ normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁ →
      Dominates S R → Dominates S R₀ → R = R₀ := fun hS' h h0 hd hd0 =>
    LogOrder.eq_of_dominates_of_mem_variety (subalgebraSpectrumProperties k) hW₁ hS' h h0 hd hd0

  have hSig9 : ∀ R ∈ G.resolvedPiece, R ∈ G.blowupChoice.second.first.psiGe₁ 9 → R ∈ effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion := by
    intro R hR h9
    obtain ⟨hlR, R1, hR1, hd⟩ := hSig1Y R hR
    have e : R = R1 := hsep hlR (hV₁sub h9.1) (hY₁sub hR1) (dominates_refl R) hd
    have hm : R ∈ G.blowupChoice.second.first.upperRegion ∩ G.blowupChoice.second.first.psiGe₁ 9 := ⟨by rw [e]; exact hR1, h9⟩
    rw [hY₁9] at hm; exact hm
  have hom0 : ∀ R ∈ effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion,
      R ∈ FieldCriterion.trivialLocus G.blowupChoice.second.first.upperRegion G.blowupChoice.tauIdeal G.blowupChoice.tauDivisorList := by
    intro R hR
    refine ⟨hom R (Or.inl hR), ?_⟩
    rw [hcτ1 R (Or.inl hR)]; exact R.one_mem
  have ha_unit : ∀ R ∈ effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion, a R = (R : Set K) := fun R hR =>
    eq_carrier_of_one_mem_of_isOpenIn hY₁o haI hR.1 (ha1 R (hom0 R hR))

  have hLa₁I : ∀ x, IsCoherentIdeal G.blowupChoice.second.first.V₁ (G.blowupChoice.second.first.list₁.divisor x) := fun x =>
    isCoherentIdeal_of_isCartierOn_effective (hLP₁.1.2 x).1 (fun R hR => heff₁ x R hR)
  have hpullV₁ : ∀ x, ∀ R ∈ G.blowupChoice.second.first.V₁, pullback G.blowupChoice.second.first.V₁ (G.blowupChoice.second.first.list₁.divisor x) R = G.blowupChoice.second.first.list₁.divisor x R :=
    fun x R hR => (ChartProperties.idealSheafAxioms k).pull_self (isVarietyOfIsOpen k _ _ _ hW₁ hV₁W ⟨R, hR⟩) (hLa₁I x) hR
  have hpullY₁ : ∀ x, ∀ R ∈ G.blowupChoice.second.first.upperRegion, pullback G.blowupChoice.second.first.upperRegion (G.blowupChoice.second.first.list₁.divisor x) R = G.blowupChoice.second.first.list₁.divisor x R :=
    fun x R hR => (ChartProperties.idealSheafAxioms k).pull_self (isVarietyOfIsOpen k _ _ _ hW₁ hY₁o ⟨R, hR⟩)
      (isCoherentIdeal_of_isCartierOn_effective (hLPY₁.1.2 x).1 (fun R hR => hEffY₁ x R hR)) hR

  have hDv9 : ∀ (b : Fin G.extendedList.length) (h : b.val < G.blowupChoice.second.first.list₁.length), ∀ R ∈ G.blowupChoice.second.first.psiGe₁ 9,
      G.extendedList.divisor b R = G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩ R := by
    intro b h R hR9
    show (if R ∈ G.resolvedPiece then G.resolvedList.divisor b R else
      if h : b.val < G.blowupChoice.second.first.list₁.length then pullback G.blowupChoice.second.first.V₁ (G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩) R else (R : Set K)) = _
    by_cases h1 : R ∈ G.resolvedPiece
    · rw [if_pos h1, (p5 b h).2 R h1]
      exact hpullY₁ _ R (hSig9 R h1 hR9).1
    · rw [if_neg h1, dif_pos h]
      exact hpullV₁ _ R hR9.1
  have hDz9 : ∀ (b : Fin G.extendedList.length), G.blowupChoice.second.first.list₁.length ≤ b.val → ∀ R ∈ G.blowupChoice.second.first.psiGe₁ 9,
      IsDivisorZeroAt (G.extendedList.divisor b) R := by
    intro b hb R hR9
    show (if R ∈ G.resolvedPiece then G.resolvedList.divisor b R else
      if h : b.val < G.blowupChoice.second.first.list₁.length then pullback G.blowupChoice.second.first.V₁ (G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩) R else (R : Set K)) =
      spanIn R {1}
    by_cases h1 : R ∈ G.resolvedPiece
    · rw [if_pos h1]; exact p6 b hb R (Or.inl (hSig9 R h1 hR9))
    · have h2 : ¬ b.val < G.blowupChoice.second.first.list₁.length := by omega
      rw [if_neg h1, dif_neg h2, ToricResolution.PrincipalMonomialIdeals.spanIn_one]

  have hJI : IsCoherentIdeal G.blowupChoice.second.first.upperRegionExtended (extendByUnitIdeal G.blowupChoice.second.first.upperRegion a) := by
    refine GluingDivisorData.isCoherentIdeal_extendByUnitIdeal hY₁o o9 haI (fun R hR => ?_) (fun R hR => ?_)
    · have hat := (ChartProperties.idealSheafAxioms k).at_pt ⟨subset_rfl, hY₁o.2⟩ haI hR
      exact ⟨hat.1, hat.2.1⟩
    · have hm : R ∈ effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion := by rw [← hY₁9]; exact hR
      exact ha1 R (hom0 R hm)
  have hJY : ∀ R ∈ G.blowupChoice.second.first.upperRegion, extendByUnitIdeal G.blowupChoice.second.first.upperRegion a R = a R := fun R hR => by
    unfold extendByUnitIdeal; rw [if_pos hR]
  have hJ9 : ∀ R ∈ G.blowupChoice.second.first.psiGe₁ 9, extendByUnitIdeal G.blowupChoice.second.first.upperRegion a R = oneIdeal R := fun R hR => by
    unfold extendByUnitIdeal
    by_cases h : R ∈ G.blowupChoice.second.first.upperRegion
    · rw [if_pos h]
      have hm : R ∈ effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion := by rw [← hY₁9]; exact ⟨h, hR⟩
      exact ha_unit R hm
    · rw [if_neg h]; rfl
  have hSig1p : G.extendedPiece = normalizedBlowup G.blowupChoice.second.first.upperRegionExtended (extendByUnitIdeal G.blowupChoice.second.first.upperRegion a) := by
    rcases G.blowupChoice.second.first.upperRegionExtended.eq_empty_or_nonempty with hE | hNe
    · have e1 : G.blowupChoice.second.first.upperRegion = ∅ := Set.eq_empty_of_subset_empty (fun R h => by
        have : R ∈ G.blowupChoice.second.first.upperRegionExtended := Or.inl h
        rw [hE] at this; exact this)
      have e2 : G.blowupChoice.second.first.psiGe₁ 9 = ∅ := Set.eq_empty_of_subset_empty (fun R h => by
        have : R ∈ G.blowupChoice.second.first.upperRegionExtended := Or.inr h
        rw [hE] at this; exact this)
      show G.resolvedPiece ∪ G.blowupChoice.second.first.psiGe₁ 9 = _
      rw [hSig1a, hE, e1, e2, nbl_emptySpace, nbl_emptySpace, Set.empty_union]
    · have hY1pv : IsNormalVariety G.blowupChoice.second.first.upperRegionExtended := isVarietyOfIsOpen k _ _ _ hW₁ hY₁po hNe
      have r1 := (ChartProperties.normalizedBlowupChartDescription k).res hY1pv hJI ⟨fun R h => Or.inl h, hY₁o.2⟩
      have r2 := (ChartProperties.normalizedBlowupChartDescription k).res hY1pv hJI ⟨fun R h => Or.inr h, o9.2⟩
      have n1 : normalizedBlowup G.blowupChoice.second.first.upperRegion (extendByUnitIdeal G.blowupChoice.second.first.upperRegion a) = G.resolvedPiece := by
        rw [hSig1a]; exact (ChartProperties.normalizedBlowupChartDescription k).congr hJY
      have n2 : normalizedBlowup (G.blowupChoice.second.first.psiGe₁ 9) (extendByUnitIdeal G.blowupChoice.second.first.upperRegion a) = G.blowupChoice.second.first.psiGe₁ 9 := by
        rcases (G.blowupChoice.second.first.psiGe₁ 9).eq_empty_or_nonempty with h9e | h9n
        · rw [h9e]; exact nbl_emptySpace _
        · have hv9 : IsNormalVariety (G.blowupChoice.second.first.psiGe₁ 9) := isVarietyOfIsOpen k _ _ _ hW₁ o9 h9n
          rw [(ChartProperties.normalizedBlowupChartDescription k).congr hJ9]
          exact ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal (ChartProperties.normalizedBlowupChartDescription k) (ChartProperties.subalgebraSpectrumProperties k) hv9
      ext R
      show R ∈ G.resolvedPiece ∪ G.blowupChoice.second.first.psiGe₁ 9 ↔ _
      constructor
      · rintro (hR | hR)
        · rw [← n1, r1.1] at hR; exact hR.1
        · rw [← n2, r2.1] at hR; exact hR.1
      · intro hR
        obtain ⟨R0, hR0, hd⟩ := exists_dominates_of_mem_nbl hR
        rcases hR0 with h | h
        · left; rw [← n1, r1.1]; exact ⟨hR, R0, h, hd⟩
        · right; rw [← n2, r2.1]; exact ⟨hR, R0, h, hd⟩

  have hOTY1p : ff.IsFrameOpen G.blowupChoice.second.first.upperRegionExtended :=
    ⟨normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁, ⟨fun _ => ⟨hBM, hY₁po, fun R hR hnB => (hOT₁.1 hBne).2.2 R (hY₁pV₁.1 hR) hnB⟩,
      fun hB => absurd hB (Set.nonempty_iff_ne_empty.1 hBne)⟩⟩
  have hJC : IsCosupportedIn G.blowupChoice.second.first.upperRegionExtended (extendByUnitIdeal G.blowupChoice.second.first.upperRegion a) (pullback ff.model ff.β) := by
    intro R hR f hf
    by_cases h : R ∈ G.blowupChoice.second.first.upperRegion
    · rw [hJY R h]; exact haC R h hf
    · have hR9 : R ∈ G.blowupChoice.second.first.psiGe₁ 9 := hR.resolve_left h
      rw [hJ9 R hR9]
      have hself : IsOpenSubspace G.blowupChoice.second.first.upperRegionExtended G.blowupChoice.second.first.upperRegionExtended := ⟨subset_rfl, hY₁po.2⟩
      have hπ : IsCoherentIdeal G.blowupChoice.second.first.upperRegionExtended (pullback ff.model ff.β) :=
        ((ChartProperties.idealSheafAxioms k).pull_idl hW hself (fun R' hR' => hO₁ R' (hY₁po.1 hR')) hβ).1
      have hfR : f ∈ R := ((ChartProperties.idealSheafAxioms k).at_pt hself hπ hR).1 hf
      exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
  have hOTSig1p : ff.IsFrameOpen G.extendedPiece := by
    rw [hSig1p]; exact FieldCriterion.isFrameOpen_nbl ff hβ hOTY1p hJI hJC
  obtain ⟨W', hW'⟩ := hOTSig1p
  obtain ⟨hBMW', hSigW', -⟩ := hW'.1 hBne
  obtain ⟨Wz, -, hWz⟩ := (hSq.2.2.2.2.1.1 Sq.length le_rfl).1
  have hSig1o' : IsOpenSubspace G.resolvedPiece Wz := by rw [hY]; exact hWz
  have hSig1open : IsOpenSubspace G.resolvedPiece G.extendedPiece := ⟨fun R h => Or.inl h, hSig1o'.2⟩
  have h9open : IsOpenSubspace (G.blowupChoice.second.first.psiGe₁ 9) G.extendedPiece := ⟨fun R h => Or.inr h, o9.2⟩
  have hSig1W' : IsOpenSubspace G.resolvedPiece W' := ⟨fun R h => hSigW'.1 (Or.inl h), hSig1o'.2⟩
  have h9W' : IsOpenSubspace (G.blowupChoice.second.first.psiGe₁ 9) W' := ⟨fun R h => hSigW'.1 (Or.inr h), o9.2⟩

  have hList : IsFrameList ff G.extendedPiece G.extendedList := by
    refine ⟨⟨W', hW'⟩, fun b => ⟨?_, ?_, (p1.1.2 b).2.2⟩⟩
    · intro R hR
      by_cases h1 : R ∈ G.resolvedPiece
      · obtain ⟨A, hA, hRA, hAS, h, h0, hDh⟩ := (p1.1.2 b).1 R h1
        refine ⟨A, hA, hRA, fun R' hR' => Or.inl (hAS hR'), h, h0, fun R' hR' => ?_⟩
        show (if R' ∈ G.resolvedPiece then G.resolvedList.divisor b R' else _) = _
        rw [if_pos (hAS hR')]; exact hDh R' hR'
      · have hR9 : R ∈ G.blowupChoice.second.first.psiGe₁ 9 := hR.resolve_left h1
        by_cases h2 : b.val < G.blowupChoice.second.first.list₁.length
        · obtain ⟨A, hA, hRA, hA9, h, h0, hDh⟩ :=
            isCartierOn_mono (hLP₁.1.2 ⟨b.val, h2⟩).1 o9V R hR9
          exact ⟨A, hA, hRA, fun R' hR' => Or.inr (hA9 hR'), h, h0, fun R' hR' => by
            rw [hDv9 b h2 R' (hA9 hR')]; exact hDh R' hR'⟩
        · obtain ⟨A, hA, hRA, hA9⟩ := o9V.2 R hR9
          exact ⟨A, hA, hRA, fun R' hR' => Or.inr (hA9 hR'), 1, one_ne_zero, fun R' hR' =>
            hDz9 b (by omega) R' (hA9 hR')⟩
    · intro R hR hnB
      by_cases h1 : R ∈ G.resolvedPiece
      · have hz := (p1.1.2 b).2.1 R h1 hnB
        show (if R ∈ G.resolvedPiece then G.resolvedList.divisor b R else _) = _
        rw [if_pos h1]; exact hz
      · have hR9 : R ∈ G.blowupChoice.second.first.psiGe₁ 9 := hR.resolve_left h1
        by_cases h2 : b.val < G.blowupChoice.second.first.list₁.length
        · show G.extendedList.divisor b R = _
          rw [hDv9 b h2 R hR9]; exact (hLP₁.1.2 _).2.1 R hR9.1 hnB
        · exact hDz9 b (by omega) R hR9
  have hLPa : IsListedPiece ff G.resolvedPiece G.extendedList := by
    refine ⟨isFrameList_mono ff hList hSig1open, fun A h hT => p1.2 A h ⟨hT.1, hT.2.1, fun x => ⟨(hT.2.2 x).1,
      fun R hR => ?_⟩⟩⟩
    have e := (hT.2.2 x).2 R hR
    have e2 : G.extendedList.divisor x R = G.resolvedList.divisor x R := if_pos (hT.2.1 hR)
    rw [← e2]; exact e
  have hLPb : IsListedPiece ff (G.blowupChoice.second.first.psiGe₁ 9) G.extendedList := by
    refine hL2a hS ff _ G.blowupChoice.second.first.list₁ G.extendedList (isListedPiece_restrict K F X π hS ff _ _ _ hLP₁ o9V)
      (isFrameList_mono ff hList h9open) ?_
    intro x
    refine ⟨⟨x.val, lt_of_lt_of_le x.isLt p4⟩, fun R hR => hDv9 _ x.isLt R hR, ?_⟩
    show G.blowupChoice.second.first.list₁.order x ∣ G.resolvedList.order ⟨x.val, _⟩
    rw [(p5 ⟨x.val, lt_of_lt_of_le x.isLt p4⟩ x.isLt).1]
  have hLPSig1p : IsListedPiece ff G.extendedPiece G.extendedList :=
    hL3c hS ff W' G.resolvedPiece (G.blowupChoice.second.first.psiGe₁ 9) G.extendedList hBne hBMW' hSig1W' h9W' hList hLPa hLPb
  have hEffp : DivisorList.IsEffective G.extendedPiece G.extendedList := by
    intro b R hR
    show (if R ∈ G.resolvedPiece then G.resolvedList.divisor b R else
      if h : b.val < G.blowupChoice.second.first.list₁.length then pullback G.blowupChoice.second.first.V₁ (G.blowupChoice.second.first.list₁.divisor ⟨b.val, h⟩) R else (R : Set K)) ⊆ _
    by_cases h1 : R ∈ G.resolvedPiece
    · rw [if_pos h1]; exact p2 b R h1
    · have hR9 : R ∈ G.blowupChoice.second.first.psiGe₁ 9 := hR.resolve_left h1
      rw [if_neg h1]
      by_cases h2 : b.val < G.blowupChoice.second.first.list₁.length
      · rw [dif_pos h2, hpullV₁ _ R hR9.1]; exact heff₁ _ R hR9.1
      · rw [dif_neg h2]

  have t9 := (strongSeeingSplits k K ff.model ff.β hW hβ (normalizedBlowup ff.model G.blowupChoice.second.first.ideal₁) G.blowupChoice.second.first.V₁ hBM hV₁W _ _
    (G.blowupChoice.second.first.seeψ₁ 9 nine_mem_thresholdLevels)).2.2
  have hfn := G.blowupChoice.second.first.ψ_fn 9 nine_mem_thresholdLevels
  have htube9 : tube ff.model ff.β (G.blowupChoice.second.first.psiGe₁ 9) = tube ff.model ff.β G.blowupChoice.second.first.V₁ ∩ {w | 9 ≤ G.blowupChoice.second.first.ψ w} := by
    show tube ff.model ff.β (effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.V₁) = _
    rw [t9, hfn]
    ext w
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  have htubeSig1 : tube ff.model ff.β G.resolvedPiece = {w | 0 ≤ G.blowupChoice.second.first.χ w ∧ 5 ≤ G.blowupChoice.second.first.ψ w} := by
    rw [hY, hii.2.2.1, htubeY₁]
  have htubeU : ∀ S T : Model k K, tube ff.model ff.β (S ∪ T) = tube ff.model ff.β S ∪ tube ff.model ff.β T := by
    intro S T
    ext w
    constructor
    · rintro ⟨R, hR | hR, hc⟩
      · exact Or.inl ⟨R, hR, hc⟩
      · exact Or.inr ⟨R, hR, hc⟩
    · rintro (⟨R, hR, hc⟩ | ⟨R, hR, hc⟩)
      · exact ⟨R, Or.inl hR, hc⟩
      · exact ⟨R, Or.inr hR, hc⟩

  obtain ⟨hO8, -⟩ := middlePreimage_isOpenIn_tauBlowup K F X π (kummerResolutionRel K F X π) hD1 hL3b hL4 hS ff G.blowupChoice
  have hLP8 := tauList_middle_isListedPiece K F X π (kummerResolutionRel K F X π) hL2a hD1 hL3b hL4 hL11 hS ff G.blowupChoice
  have hYs_i : Sq.coarseSpace Sq.length = normalizedBlowup (normalizedBlowup G.blowupChoice.second.first.upperRegion G.blowupChoice.tauIdeal) G.blowupIdeal := hY.symm.trans G.blowupIdeal_spec.2.2.2
  have hinv := hv.2 G.blowupIdeal G.blowupIdeal_spec.1 G.blowupIdeal_spec.2.1 hYs_i G.blowupChoice.second.middlePreimage hO8 hLP8
  have hYYs : G.middleResolvedPart = normalizedBlowup G.blowupChoice.second.middlePreimage G.blowupIdeal := by
    rcases G.blowupChoice.second.first.upperRegion.eq_empty_or_nonempty with hE | hNe
    · have e0 : G.blowupChoice.tauBlowup = ∅ := by
        show normalizedBlowup G.blowupChoice.second.first.upperRegion G.blowupChoice.tauIdeal = ∅
        rw [hE]; exact nbl_emptySpace _
      have e1 : G.blowupChoice.second.middlePreimage = ∅ := Set.eq_empty_of_subset_empty (fun R h => by
        have := hO8.1 h; rw [e0] at this; exact this)
      have e2 : G.resolvedPiece = ∅ := by rw [G.blowupIdeal_spec.2.2.2, e0]; exact nbl_emptySpace _
      show preimageModel G.resolvedPiece G.blowupChoice.second.middlePreimage = _
      rw [e1, e2, nbl_emptySpace]
      ext R; simp [preimageModel]
    · have hY1v : IsNormalVariety G.blowupChoice.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ hY₁o hNe
      have hYτv : IsNormalVariety G.blowupChoice.tauBlowup := ((ChartProperties.normalizedBlowupChartDescription k).var hY1v hI).1
      have r := (ChartProperties.normalizedBlowupChartDescription k).res hYτv G.blowupIdeal_spec.1 hO8
      show preimageModel G.resolvedPiece G.blowupChoice.second.middlePreimage = _
      rw [r.1, ← G.blowupIdeal_spec.2.2.2]; rfl
  have hpre9 : preimageModel G.resolvedPiece (effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion) = effectiveLocus ff.model (G.blowupChoice.second.first.pψ 9) G.blowupChoice.second.first.upperRegion := by
    ext R
    constructor
    · rintro ⟨hR, R₀, hR₀, hd⟩
      rw [hY] at hR
      have e := (hiso R₀ (hom R₀ (Or.inl hR₀))).2 R hR hd
      rw [e]; exact hR₀
    · intro hR
      exact ⟨by rw [hY]; exact (hiso R (hom R (Or.inl hR))).1, R, hR, dominates_refl R⟩
  refine ⟨⟨by rw [hY]; exact hii.1, ⟨a, haI, haC, hSig1a⟩, htubeSig1⟩, hpre9, ⟨a, haI, haC, ha_unit, hSig1a, hSig1p⟩,
    ⟨⟨⟨W', hW'⟩, hPG hS ff _ _ hLPSig1p⟩, ?_, hSig1open, ?_⟩,
    ⟨fun R hR => G.blowupIdeal_spec.2.1 R (hO8.1 hR), hinv, hYYs⟩, hEffp, hLPSig1p⟩
  · show tube ff.model ff.β (G.resolvedPiece ∪ G.blowupChoice.second.first.psiGe₁ 9) = _
    rw [htubeU, htubeSig1, htube9]
  · ext R
    constructor
    · rintro ⟨hR, R0, hR0, hd⟩
      rcases hR with hR | hR
      · obtain ⟨hlR, R1, hR1, hd1⟩ := hSig1Y R hR
        have e : R1 = R0 := hsep hlR (hY₁sub hR1) (hV₁sub hR0.1) hd1 hd
        have hm : R0 ∈ G.blowupChoice.second.first.upperRegion ∩ G.blowupChoice.second.first.psiGe₁ 9 := ⟨by rw [← e]; exact hR1, hR0⟩
        rw [hY₁9] at hm
        have e2 := (hiso R0 (hom R0 (Or.inl hm))).2 R (by rw [← hY]; exact hR) hd
        rw [e2]; exact hR0
      · exact hR
    · intro hR; exact ⟨Or.inr hR, R, hR, dominates_refl R⟩

end Main

end Foliation.AllRanks.Global.ListedStructures
