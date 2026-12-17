import Foliation.AllRanks.Global.FieldCriterion.FrameBetaIsIdeal
import Foliation.AllRanks.Global.LocalGoodness.KummerChartAway
import Foliation.AllRanks.Global.FieldCriterion.EtaleSubalgebraLocalization

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem dominates_self (R : Subalgebra k L) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k L} {T : Set L} (h1 : (1 : L) ∈ T) (hT : T ⊆ (R : Set L)) :
    spanIn R T = spanIn R {1} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hT hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span h1

theorem dominates_trans_of_dominates {A B C : Subalgebra k L} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem isLocalSubalgebra_of_mem_nbl' [Desingularization.PerfectBaseField k] {W : Model k L} {J : IdealSheaf k L} {R : Subalgebra k L} (h : R ∈ normalizedBlowup W J) :
    IsLocalSubalgebra R := by
  obtain ⟨R₀, -, j, -, -, A, -, hRA, -⟩ := h
  exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).1

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem dominates_toE_toE (K : IntermediateField k E) {R R' : Subalgebra k K} (h : Dominates R' R) :
    Dominates (Statement.mapToExtension K R') (Statement.mapToExtension K R) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hxU⟩
  obtain ⟨y, hy, rfl⟩ := hx
  have hyN : y ∈ nonUnits R := by
    refine ⟨hy, fun hU => hxU ⟨⟨y, hy, rfl⟩, (map_ne_zero K.val).2 hU.2.1, ⟨y⁻¹, hU.2.2, map_inv₀ K.val y⟩⟩⟩
  have hyN' := (h.2 hyN).2
  refine ⟨⟨y, h.1 hy, rfl⟩, ?_⟩
  rintro ⟨-, hne, z, hz, hzeq⟩
  have hz' : z = y⁻¹ := by
    apply Subtype.val_injective
    have hzz : (z : E) = (y : E)⁻¹ := hzeq
    rw [hzz]
    first
      | exact (IntermediateField.coe_inv y).symm
      | simp
  refine hyN' ⟨h.1 hy, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
  rw [← hz']
  exact hz

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem exists_mem_W_dominated_of_isFrameOpen [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {R : Subalgebra k K} (hR : R ∈ V) : ∃ R₂ ∈ ff.model, Dominates R R₂ := by
  obtain ⟨W', h1, h2⟩ := hV
  by_cases hB : ff.residualLocus.Nonempty
  · obtain ⟨hBM, hVW', -⟩ := h1 hB
    obtain ⟨J, -, rfl⟩ := hBM
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := hVW'.1 hR
    exact ⟨R₂, hR₂, hd⟩
  · have hB' : ff.residualLocus = ∅ := Set.not_nonempty_iff_eq_empty.1 hB
    obtain ⟨-, hVξ⟩ := h2 hB'
    exact ⟨R, ff.isOpenIn_adaptedNbhd.1 (hVξ.1 hR), dominates_self R⟩

theorem isNormalVariety_of_isFrameOpen' [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    (hne : V.Nonempty) : IsNormalVariety V := by
  obtain ⟨W', h1, h2⟩ := hV
  by_cases hB : ff.residualLocus.Nonempty
  · obtain ⟨hBM, hVW', -⟩ := h1 hB
    exact (ChartProperties.normalVarietyProperties k).openVar _ V W' (Curves.GlobalStep.Seeing.isFrameBlowupModel_isVariety_modif ff.isNormalVariety hBM).1 hVW' hne
  · obtain ⟨-, hVξ⟩ := h2 (Set.not_nonempty_iff_eq_empty.1 hB)
    have hξ : IsNormalVariety ff.Vξ := (ChartProperties.normalVarietyProperties k).openVar _ ff.Vξ ff.model ff.isNormalVariety ff.isOpenIn_adaptedNbhd ⟨ff.ξ, ff.mem_adaptedNbhd⟩
    exact (ChartProperties.normalVarietyProperties k).openVar _ V ff.Vξ hξ hVξ hne

theorem spanIn_one_of_not_overB [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {af : IdealSheaf k K} (haf : IsCoherentIdeal V af) (hcos : IsCosupportedIn V af (pullback ff.model ff.β)) {R : Subalgebra k K} (hR : R ∈ V)
    (hnot : ¬ ff.IsOverResidualLocus R) : af R = spanIn R {1} := by
  have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen' K F X π ff hV ⟨R, hR⟩
  have h1 : (1 : K) ∈ pullback ff.model ff.β R := by
    unfold FrameData.IsOverResidualLocus at hnot
    exact not_not.1 hnot
  obtain ⟨-, n, hn⟩ := hcos R hR h1
  rw [one_pow] at hn
  have hvOpen : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => (ChartProperties.normalVarietyProperties k).pt hv hR⟩
  obtain ⟨hsub, hspan, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hvOpen haf hR
  rw [hspan] at hn
  rw [← hspan]
  exact spanIn_eq_spanIn_one_of_one_mem hn hsub

theorem principal_of_not_overB [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {af : IdealSheaf k K} (haf : IsCoherentIdeal V af) (hcos : IsCosupportedIn V af (pullback ff.model ff.β)) {R : Subalgebra k K} (hR : R ∈ V)
    (hnot : ¬ ff.IsOverResidualLocus R) : IsPrincipalAt af R :=
  ⟨1, spanIn_one_of_not_overB K F X π ff hV haf hcos hR hnot⟩

theorem not_overB_of_dominates' (ff : FrameData K F X π) {R₀ R' : Subalgebra k K} (hd : Dominates R' R₀)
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
    exact ⟨R₂, hR₂, dominates_trans_of_dominates hd hd2, hf⟩
  exact Submodule.span_mono hsub h2

theorem mem_nbl_not_overB_iff (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) :
    ∀ R : Subalgebra k K, (R ∈ normalizedBlowup V af ∧ ¬ ff.IsOverResidualLocus R) ↔ (R ∈ V ∧ ¬ ff.IsOverResidualLocus R) := by
  have : IsAlgClosed k := h0.1
  have hVo : ff.IsFrameOpen V := hD.1.1.1
  have haf : IsCoherentIdeal V af := hD.2.1
  have hcos : IsCosupportedIn V af (pullback ff.model ff.β) := hD.2.2.1
  intro R
  constructor
  · rintro ⟨hR, hnot⟩
    have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_mem_nbl' hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR
    have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen' K F X π ff hVo ⟨R₀, hR₀⟩
    obtain ⟨R₂, hR₂, hd2⟩ := exists_mem_W_dominated_of_isFrameOpen K F X π ff hVo hR₀
    have hnot0 : ¬ ff.IsOverResidualLocus R₀ := not_isOverResidualLocus_of_dominates ff hRl (isLocalSubalgebra_of_mem_variety hv hR₀) hR₂ hd hd2 hnot
    have hR₀Y : R₀ ∈ normalizedBlowup V af :=
      ((ChartProperties.normalizedBlowupChartDescription k).of_princ hv haf hR₀).2 (principal_of_not_overB K F X π ff hVo haf hcos hR₀ hnot0)
    have hY : IsNormalVariety (normalizedBlowup V af) := ((ChartProperties.normalizedBlowupChartDescription k).var hv haf).1
    have heq : R = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hY hR hR₀Y hRl (dominates_self R) hd
    rw [heq]
    exact ⟨hR₀, hnot0⟩
  · rintro ⟨hR, hnot⟩
    have hv : IsNormalVariety V := isNormalVariety_of_isFrameOpen' K F X π ff hVo ⟨R, hR⟩
    exact ⟨((ChartProperties.normalizedBlowupChartDescription k).of_princ hv haf hR).2 (principal_of_not_overB K F X π ff hVo haf hcos hR hnot), hnot⟩

theorem toE_away_eq_awayE_toE (K : IntermediateField k E) (A : Subalgebra k K) (g : K) :
    Statement.mapToExtension K (away A g) = InvariantIdeals.awayIn (Statement.mapToExtension K A) (g : E) := by
  unfold Statement.mapToExtension away InvariantIdeals.awayIn
  rw [AlgHom.map_adjoin, Set.image_union, Set.image_singleton, ← Subalgebra.coe_map, map_inv₀]
  rfl

theorem coe_mem_toE_of_mem {K : IntermediateField k E} {A : Subalgebra k K} {b : K} (hb : b ∈ A) : (b : E) ∈ Statement.mapToExtension K A :=
  Subalgebra.mem_map.2 ⟨b, hb, rfl⟩

end Foliation.AllRanks.Global.FieldCriterion
