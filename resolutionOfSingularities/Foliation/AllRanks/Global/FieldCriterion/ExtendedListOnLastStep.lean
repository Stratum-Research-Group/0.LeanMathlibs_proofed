import Foliation.AllRanks.Global.FieldCriterion.PreGoodFromResolutionCover
import Foliation.AllRanks.Global.FieldCriterion.NormalizedBlowupOpenOfType
import Foliation.AllRanks.Global.FieldCriterion.NormalizedBlowupChain

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isCartierOn_congr {V : Model k K} {D D' : IdealSheaf k K} (h : IsCartierOn V D) (he : ∀ R ∈ V, D R = D' R) :
    IsCartierOn V D' := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV, g, hg0, hg⟩ := h R hR
  exact ⟨A, hA, hRA, hAV, g, hg0, fun R' hR' => by rw [← he R' (hAV hR')]; exact hg R' hR'⟩

theorem resLast_eq_nbl_resStep (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (j : ℕ) (hj : j ≤ S.length) :
    ∃ a : IdealSheaf k K, IsCoherentIdeal (S.coarseSpace j) a ∧ IsCosupportedIn (S.coarseSpace j) a (pullback ff.model ff.β) ∧ S.coarseSpace S.length = normalizedBlowup (S.coarseSpace j) a := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π h0 ff
  have hchain := resChain_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE
  have h1p := hS.2.2.2.2.1
  rcases Nat.lt_or_ge j S.length with hlt | hge
  · have hc := nbl_chain_eq_nbl ff hβ (fun n => S.coarseSpace (j + n)) (fun n => S.coarseIdeal (j + n)) (S.length - j) (hchain j hj).1
      (fun i hi => (h1p.2 (j + i) (by omega)).2.1)
      (fun i hi => resIdeal_isCosupportedIn_overB K F X π h0 ff hβ hD hCP hS hNE (j + i) (by omega) (hchain (j + i) (by omega)).1)
      (fun i hi => (h1p.2 (j + i) (by omega)).2.2.1) (S.length - j) le_rfl
    obtain ⟨a, ha, hac, he⟩ := hc.2 (by omega)
    refine ⟨a, ha, hac, ?_⟩
    have hjl : j + (S.length - j) = S.length := by omega
    simp only [Nat.add_zero, hjl] at he
    exact he
  · have hjl : j = S.length := le_antisymm hj hge
    subst hjl
    refine ⟨oneIdeal, ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal _, fun R hR => ?_, ?_⟩
    · have hv : IsNormalVariety (S.coarseSpace S.length) := isNormalVariety_of_isFrameOpen K F X π ff (hchain S.length le_rfl).1 ⟨R, hR⟩
      have hover : LiesOver (S.coarseSpace S.length) ff.model := fun R' hR' => exists_dominated_mem_W K F X π ff (hchain S.length le_rfl).1 hR'
      have hπ : IsCoherentIdeal (S.coarseSpace S.length) (pullback ff.model ff.β) :=
        ((ChartProperties.idealSheafAxioms k).pull_idl ff.isNormalVariety ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩ hover hβ).1
      exact Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) hv (ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal _) hπ
        (fun R' _ _ => R'.one_mem) R hR
    · rcases (S.coarseSpace S.length).eq_empty_or_nonempty with he | hne
      · rw [he, nbl_empty_left]
      · exact (ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal (ChartProperties.normalizedBlowupChartDescription k) (ChartProperties.subalgebraSpectrumProperties k)
          (isNormalVariety_of_isFrameOpen K F X π ff (hchain S.length le_rfl).1 hne)).symm

theorem isCartierOn_resDivisor_zero_off_overB (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (i : ℕ) (hi : i < S.length) :
    IsCartierOn (S.coarseSpace S.length) (pullback (S.coarseSpace i) (S.coarseIdeal i)) ∧
      ∀ R ∈ S.coarseSpace S.length, ¬ ff.IsOverResidualLocus R → IsDivisorZeroAt (pullback (S.coarseSpace i) (S.coarseIdeal i)) R := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hchain := resChain_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE
  have h1p := hS.2.2.2.2.1
  obtain ⟨hC, -⟩ := isCartierOn_exceptional_of_isResolutionOutput K F X π h0 hCP hS i hi
  have hZ := exceptional_trivial_offB K F X π h0 ff hD hCP hS hNE i hi
  set D : IdealSheaf k K := pullback (S.coarseSpace i) (S.coarseIdeal i) with hDdef
  let Mi : DivisorList k K := ⟨1, fun _ => D, fun _ => 1⟩
  have hMi : IsFrameList ff (S.coarseSpace (i + 1)) Mi :=
    ⟨(hchain (i + 1) (by omega)).1, fun _ => ⟨hC, fun R hR hn => hZ R hR hn, le_rfl⟩⟩
  obtain ⟨a, ha, hac, hYa⟩ := resLast_eq_nbl_resStep K F X π h0 ff hD hCP hS hNE (i + 1) (by omega)
  have hL := isFrameList_pullback_nbl K F X π h0 ff hMi ha hac
  rw [← hYa] at hL
  obtain ⟨hC', hZ', -⟩ := hL.2 ⟨0, Nat.one_pos⟩

  have heq : ∀ R ∈ S.coarseSpace S.length, pullback (S.coarseSpace (i + 1)) D R = D R := by
    intro R hR
    have hv1 : IsNormalVariety (S.coarseSpace (i + 1)) := by
      rw [hYa] at hR
      obtain ⟨R₁, hR₁, -⟩ := exists_dominated_of_mem_nbl hR
      exact isNormalVariety_of_isFrameOpen K F X π ff (hchain (i + 1) (by omega)).1 ⟨R₁, hR₁⟩
    have hR' := hR
    rw [hYa] at hR'
    obtain ⟨R₁, hR₁, hd1⟩ := exists_dominated_of_mem_nbl hR'
    have hstep : S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := (h1p.2 i hi).2.2.1
    have hR₁' : R₁ ∈ normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := by rw [← hstep]; exact hR₁
    obtain ⟨R₂, hR₂, -⟩ := exists_dominated_of_mem_nbl hR₁'
    have hv0 : IsNormalVariety (S.coarseSpace i) := isNormalVariety_of_isFrameOpen K F X π ff (hchain i (by omega)).1 ⟨R₂, hR₂⟩
    have hov : LiesOver (S.coarseSpace (i + 1)) (S.coarseSpace i) := by
      rw [hstep]; exact ((ChartProperties.normalizedBlowupChartDescription k).var hv0 (h1p.2 i hi).2.1).2.1.1
    exact (ChartProperties.idealSheafAxioms k).pull_pull hv0 hv1 hov (isLocalSubalgebra_of_mem_nbl hR') ⟨R₁, hR₁, hd1⟩
  refine ⟨isCartierOn_congr K hC' heq, fun R hR hn => ?_⟩
  have hz := hZ' R hR hn
  unfold IsDivisorZeroAt at hz ⊢
  show D R = spanIn R {1}
  rw [← heq R hR]
  exact hz

theorem isFrameList_resolvedList (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    IsFrameList ff (S.coarseSpace S.length) (resolvedList V La Mb af S) := by
  have hchain := resChain_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE
  have hLY : IsFrameList ff (normalizedBlowup V af) (listOnBlowup V La Mb) := (nbl_isFrameOpen_isFrameList_listOnBlowup K F X π h0 ff hD).2.2
  obtain ⟨a, ha, hac, hYa⟩ := resLast_eq_nbl_resStep K F X π h0 ff hD hCP hS hNE 0 (Nat.zero_le _)
  rw [hS.1] at ha hac hYa
  have h1 := isFrameList_pullback_nbl K F X π h0 ff hLY ha hac
  rw [← hYa] at h1
  have h2 : IsFrameList ff (S.coarseSpace S.length) (exceptionalList S) := by
    refine ⟨(hchain S.length le_rfl).1, fun b => ?_⟩
    obtain ⟨hC, hZ⟩ := isCartierOn_resDivisor_zero_off_overB K F X π h0 ff hD hCP hS hNE b.val b.isLt
    refine ⟨hC, hZ, ?_⟩
    show 1 ≤ S.rootOrder b.val * S.integralClosureExponent b.val
    have he : 0 < S.rootOrder b.val := (hS.2.2.1 b.val b.isLt).1
    have hn : 0 < S.integralClosureExponent b.val := (hS.2.2.2.2.1.2 b.val b.isLt).2.2.2.1
    exact Nat.mul_pos he hn
  exact isFrameList_concat_of_isFrameList K F X π h1 h2

end Foliation.AllRanks.Global.FieldCriterion
