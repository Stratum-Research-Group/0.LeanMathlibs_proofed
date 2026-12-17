import Foliation.AllRanks.Global.FieldCriterion.ExceptionalSupportedOverB

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem isNormalVariety_of_isFrameOpen [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    (hne : V.Nonempty) : IsNormalVariety V := by
  obtain ⟨W', h1, h2⟩ := hV
  by_cases hB : ff.residualLocus.Nonempty
  · obtain ⟨hBM, hVW', -⟩ := h1 hB
    exact (ChartProperties.normalVarietyProperties k).openVar _ V W' (Curves.GlobalStep.Seeing.isFrameBlowupModel_isVariety_modif ff.isNormalVariety hBM).1 hVW' hne
  · obtain ⟨-, hVξ⟩ := h2 (Set.not_nonempty_iff_eq_empty.1 hB)
    have hξ : IsNormalVariety ff.Vξ := (ChartProperties.normalVarietyProperties k).openVar _ ff.Vξ ff.model ff.isNormalVariety ff.isOpenIn_adaptedNbhd ⟨ff.ξ, ff.mem_adaptedNbhd⟩
    exact (ChartProperties.normalVarietyProperties k).openVar _ V ff.Vξ hξ hVξ hne

theorem eq_one_offB_of_isCosupportedIn [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {af : IdealSheaf k K} (haf : IsCoherentIdeal V af) (hcos : IsCosupportedIn V af (pullback ff.model ff.β)) {R : Subalgebra k K} (hR : R ∈ V)
    (hnot : ¬ ff.IsOverResidualLocus R) : af R = spanIn R {1} := by
  have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen K F X π ff hV ⟨R, hR⟩
  have h1 : (1 : K) ∈ pullback ff.model ff.β R := by
    unfold FrameData.IsOverResidualLocus at hnot
    exact not_not.1 hnot
  obtain ⟨-, n, hn⟩ := hcos R hR h1
  rw [one_pow] at hn
  have hvOpen : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
  obtain ⟨hsub, hspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hvOpen haf hR
  rw [hspan] at hn
  rw [← hspan]
  exact spanIn_eq_one_of_one_mem hn hsub

theorem principal_offB_of_isCosupportedIn [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {af : IdealSheaf k K} (haf : IsCoherentIdeal V af) (hcos : IsCosupportedIn V af (pullback ff.model ff.β)) {R : Subalgebra k K} (hR : R ∈ V)
    (hnot : ¬ ff.IsOverResidualLocus R) : IsPrincipalAt af R :=
  ⟨1, eq_one_offB_of_isCosupportedIn K F X π ff hV haf hcos hR hnot⟩

theorem nbl_offB_eq_offB (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) :
    ∀ R : Subalgebra k K, (R ∈ normalizedBlowup V af ∧ ¬ ff.IsOverResidualLocus R) ↔ (R ∈ V ∧ ¬ ff.IsOverResidualLocus R) := by
  have : IsAlgClosed k := h0.1
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  have haf : IsCoherentIdeal V af := hD.2.1
  have hcos : IsCosupportedIn V af (pullback ff.model ff.β) := hD.2.2.1
  intro R
  constructor
  · rintro ⟨hR, hnot⟩
    have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_mem_nbl hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR
    have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen K F X π ff hVo ⟨R₀, hR₀⟩
    obtain ⟨R₂, hR₂, hd2⟩ := exists_dominated_mem_W K F X π ff hVo hR₀
    have hnot0 : ¬ ff.IsOverResidualLocus R₀ := not_isOverResidualLocus_of_dominates ff hRl (isLocalSubalgebra_of_mem_variety hv hR₀) hR₂ hd hd2 hnot
    have hR₀Y : R₀ ∈ normalizedBlowup V af :=
      ((ChartProperties.normalizedBlowupChartDescription k).of_princ hv haf hR₀).2 (principal_offB_of_isCosupportedIn K F X π ff hVo haf hcos hR₀ hnot0)
    have hY : IsNormalVariety (normalizedBlowup V af) := ((ChartProperties.normalizedBlowupChartDescription k).var hv haf).1
    have heq : R = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hY hR hR₀Y hRl (dominates_refl R) hd
    rw [heq]
    exact ⟨hR₀, hnot0⟩
  · rintro ⟨hR, hnot⟩
    have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen K F X π ff hVo ⟨R, hR⟩
    exact ⟨((ChartProperties.normalizedBlowupChartDescription k).of_princ hv haf hR).2 (principal_offB_of_isCosupportedIn K F X π ff hVo haf hcos hR hnot), hnot⟩

theorem not_overB_of_dominates (ff : FrameData K F X π) {R₀ R' : Subalgebra k K} (hd : Dominates R' R₀)
    (h : ¬ ff.IsOverResidualLocus R₀) : ¬ ff.IsOverResidualLocus R' := by
  unfold FrameData.IsOverResidualLocus at h ⊢
  intro hO
  apply h
  intro h1
  apply hO
  have h2 : (1 : K) ∈ spanIn R' (pullback ff.model ff.β R₀) := Submodule.subset_span h1
  unfold pullback at h2
  rw [Curves.GlobalStep.Seeing.spanIn_spanIn_of_le hd.1] at h2
  unfold pullback
  unfold spanIn at h2 ⊢
  have hsub : {f | ∃ R ∈ ff.model, Dominates R₀ R ∧ f ∈ ff.β R} ⊆ {f | ∃ R ∈ ff.model, Dominates R' R ∧ f ∈ ff.β R} := by
    rintro f ⟨R₂, hR₂, hd2, hf⟩
    exact ⟨R₂, hR₂, dominates_trans hd hd2, hf⟩
  exact Submodule.span_mono hsub h2

theorem nonEtaleLocusOver_of_over_compl_invertibleLocus (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    (hNE : ∀ R ∈ Stages.nonEtaleLocus K CS (normalizedBlowup V af), ∀ R₀ ∈ V, Dominates R R₀ → R₀ ∉ invertibleLocus V af Mb) :
    NonEtaleLocusOver K F X π ff V af Mb CS := by
  have : IsAlgClosed k := h0.1
  intro R hR R₀ hR₀ hd
  refine ⟨hNE R hR R₀ hR₀ hd, ?_⟩
  by_contra hnot
  apply hNE R hR R₀ hR₀ hd
  refine ⟨hR₀, ⟨1, one_ne_zero, eq_one_offB_of_isCosupportedIn K F X π ff hD.1.1.1 hD.2.1 hD.2.2.1 hR₀ hnot⟩, ?_⟩
  intro R' hR' hd' c
  exact ((hD.2.2.2.1.2 c).2.1) R' hR' (not_overB_of_dominates K F X π ff hd' hnot)

end Foliation.AllRanks.Global.FieldCriterion
