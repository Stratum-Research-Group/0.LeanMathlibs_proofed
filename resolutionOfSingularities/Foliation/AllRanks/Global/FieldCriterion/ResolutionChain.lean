import Foliation.AllRanks.Global.FieldCriterion.ComplementOfBUnchanged
import Foliation.AllRanks.Global.FieldCriterion.FrameBetaIsIdeal
import Foliation.Compat.SlicingLemmas.MulInvIdealOfCutOutByBoundary
import Foliation.AllRanks.Global.Stages.SystemChartLocalization

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical
open Curves.GlobalStep

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem exists_isFrameBlowupModel_isOpenIn_of_isFrameOpen [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V) :
    ∃ W', IsFrameBlowupModel ff.model ff.β W' ∧ IsOpenSubspace V W' := by
  obtain ⟨W', h1, h2⟩ := hV
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · obtain ⟨-, hVo⟩ := h2 hB
    exact ⟨ff.model, ⟨oneIdeal, ⟨ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal ff.model, fun R _ f hf =>
      ⟨hf.1, 1, by rw [pow_one]; exact Submodule.subset_span hf.1⟩⟩,
      (ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal (ChartProperties.normalizedBlowupChartDescription k) (ChartProperties.subalgebraSpectrumProperties k) ff.isNormalVariety).symm⟩,
      isOpenIn_trans' hVo ff.isOpenIn_adaptedNbhd⟩
  · obtain ⟨hW'B, hVo, -⟩ := h1 hB
    exact ⟨W', hW'B, hVo⟩

theorem one_mem_resIdeal_of_not_overB (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∀ i < S.length, ∀ R ∈ S.coarseSpace i, ¬ ff.IsOverResidualLocus R → (1 : K) ∈ S.coarseIdeal i R := by
  have : IsAlgClosed k := h0.1
  have hEt := isEtaleChart_of_isResolutionOutput K F X π hCP hS
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  obtain ⟨-, hX, -, ⟨W, hW, hVW⟩, -⟩ := hCP
  obtain ⟨hY0, -, -, -, h1p, h2, -⟩ := hS
  intro i hi R₁ hR₁ hnot
  obtain ⟨W', hW', hYW'⟩ := (h1p.1 i (le_of_lt hi)).1
  have hv : IsNormalVariety (S.coarseSpace i) := isNormalVariety_of_openIn_model hX hW' hYW' ⟨R₁, hR₁⟩
  have hRl : IsLocalSubalgebra R₁ := isLocalSubalgebra_of_mem_variety hv hR₁
  by_contra h1
  obtain ⟨c, Q, hQ, hlies, hj⟩ := ((h1p.2 i hi).2.2.2.2.2 R₁ hR₁).1 h1
  obtain ⟨R₀₀, hR₀₀, hd00⟩ :=
    dominates_base_of_nbl_chain S.coarseSpace S.coarseIdeal S.length (fun i hi => (h1p.2 i hi).2.2.1) i (le_of_lt hi) R₁ hR₁
  have hlies0 : Stages.LiesOverPoint K ((S.charts i).chart c) Q R₀₀ := dominates_trans hlies (dominates_toE K hd00)
  have hNEc := h2.1 i hi _ (hEt i (le_of_lt hi) c) (Stages.isSystemChart_member K _ c) Q hQ hj R₀₀ hR₀₀ hlies0
  rw [hY0] at hNEc hR₀₀
  obtain ⟨R₃, hR₃, -, -, -, -, -, -, hd3⟩ := id hR₀₀
  have hOB := (hNE R₀₀ hNEc R₃ hR₃ hd3).2
  have hVv : IsNormalVariety V := isNormalVariety_of_openIn_model hX hW hVW ⟨R₃, hR₃⟩
  obtain ⟨R₂, hR₂, hd2⟩ := exists_dominated_mem_W K F X π ff hVo hR₃
  exact not_isOverResidualLocus_of_dominates ff hRl (isLocalSubalgebra_of_mem_variety hVv hR₃) hR₂ (dominates_trans hd00 hd3) hd2 hnot hOB

theorem resIdeal_isCosupportedIn_overB (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) (hβ : IsCoherentIdeal ff.model ff.β) {V : Model k K}
    {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (i : ℕ) (hi : i < S.length) (hYo : ff.IsFrameOpen (S.coarseSpace i)) :
    IsCosupportedIn (S.coarseSpace i) (S.coarseIdeal i) (pullback ff.model ff.β) := by
  have : IsAlgClosed k := h0.1
  have hone := one_mem_resIdeal_of_not_overB K F X π h0 ff hD hCP hS hNE i hi
  have hc : IsCoherentIdeal (S.coarseSpace i) (S.coarseIdeal i) := (hS.2.2.2.2.1.2 i hi).2.1
  intro R hR
  have hv : IsNormalVariety (S.coarseSpace i) := isNormalVariety_of_isFrameOpen K F X π ff hYo ⟨R, hR⟩
  have hover : LiesOver (S.coarseSpace i) ff.model := fun R' hR' => exists_dominated_mem_W K F X π ff hYo hR'
  have hπ : IsCoherentIdeal (S.coarseSpace i) (pullback ff.model ff.β) :=
    ((ChartProperties.idealSheafAxioms k).pull_idl ff.isNormalVariety ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩ hover hβ).1
  exact Desingularization.SemistableReduction.SingularLocusIdeals.MulInvMinorsIdealStableOnRestriction.isCosupportedIn_of_one_mem (ChartProperties.subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k) hv hc hπ
    (fun R' hR' h1 => hone R' hR' (fun hO => hO h1)) R hR

theorem resChain_isFrameOpen_eq_nbl (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∀ i ≤ S.length, ff.IsFrameOpen (S.coarseSpace i) ∧ tube ff.model ff.β (S.coarseSpace i) = tube ff.model ff.β V ∧
      ∃ a : IdealSheaf k K, IsCoherentIdeal V a ∧ IsCosupportedIn V a (pullback ff.model ff.β) ∧ S.coarseSpace i = normalizedBlowup V a := by
  have : IsAlgClosed k := h0.1
  have : CharZero k := h0.2.1
  have hβ : IsCoherentIdeal ff.model ff.β := frameReducedIdealIsIdeal_holds k E K F X π h0 ff
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  have haf : IsCoherentIdeal V af := hD.2.1
  have hafc : IsCosupportedIn V af (pullback ff.model ff.β) := hD.2.2.1
  have hY0 : S.coarseSpace 0 = normalizedBlowup V af := hS.1
  have h1p := hS.2.2.2.2.1
  obtain ⟨W', hW'B, hVW'⟩ := exists_isFrameBlowupModel_isOpenIn_of_isFrameOpen K F X π ff hVo
  have hL := FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W' V hW'B hVW'
  intro i
  induction i with
  | zero =>
    intro _
    rw [hY0]
    exact ⟨isFrameOpen_nbl ff hβ hVo haf hafc, (hL af haf hafc).1.2.2.1, af, haf, hafc, rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨hYo, hT, a, ha, hac, hYa⟩ := ih (by omega)
    have hc : IsCoherentIdeal (S.coarseSpace i) (S.coarseIdeal i) := (h1p.2 i (by omega)).2.1
    have hcc := resIdeal_isCosupportedIn_overB K F X π h0 ff hβ hD hCP hS hNE i (by omega) hYo
    have hstep : S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := (h1p.2 i (by omega)).2.2.1
    obtain ⟨W'', hW''B, hYW''⟩ := exists_isFrameBlowupModel_isOpenIn_of_isFrameOpen K F X π ff hYo
    have hLi := FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W'' (S.coarseSpace i) hW''B hYW'' (S.coarseIdeal i) hc hcc
    have hO : ff.IsFrameOpen (S.coarseSpace (i + 1)) := by
      rw [hstep]; exact isFrameOpen_nbl ff hβ hYo hc hcc
    have hT' : tube ff.model ff.β (S.coarseSpace (i + 1)) = tube ff.model ff.β V := by
      rw [hstep, hLi.1.2.2.1, hT]
    refine ⟨hO, hT', ?_⟩
    rw [hYa] at hc hcc
    obtain ⟨a', ha', hac', heq⟩ := (hL a ha hac).2 (S.coarseIdeal i) hc hcc
    exact ⟨a', ha', hac', by rw [hstep, hYa, heq]⟩

theorem resLast_isFrameOpen_eq_nbl (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ff.IsFrameOpen (S.coarseSpace S.length) ∧ tube ff.model ff.β (S.coarseSpace S.length) = tube ff.model ff.β V ∧
      ∃ a : IdealSheaf k K, IsCoherentIdeal V a ∧ IsCosupportedIn V a (pullback ff.model ff.β) ∧ S.coarseSpace S.length = normalizedBlowup V a :=
  resChain_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE S.length le_rfl

end Foliation.AllRanks.Global.FieldCriterion
