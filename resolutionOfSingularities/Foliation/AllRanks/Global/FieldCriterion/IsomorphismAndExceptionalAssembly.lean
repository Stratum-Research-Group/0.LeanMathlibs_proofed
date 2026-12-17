import Foliation.AllRanks.Global.FieldCriterion.ExceptionalSupportedOverB
import Foliation.AllRanks.Global.FieldCriterion.EffectiveListPullback

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem resolutionSequence_invertible_and_iso_over_invertibleLocus (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS)
    (hPiece : IsPreGoodPiece K F X π ff (S.coarseSpace S.length))
    (hBl : ∃ a : IdealSheaf k K, IsCoherentIdeal V a ∧ IsCosupportedIn V a (pullback ff.model ff.β) ∧
      (∀ R ∈ invertibleLocus V af Mb, ∃ g : K, g ≠ 0 ∧ a R = spanIn R {g}) ∧ (∀ R ∈ trivialLocus V af Mb, (1 : K) ∈ a R) ∧
      S.coarseSpace S.length = normalizedBlowup V a)
    (hTube : Curves.GlobalStep.tube ff.model ff.β (S.coarseSpace S.length) = Curves.GlobalStep.tube ff.model ff.β V) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S :=
  ⟨hPiece, hBl, hTube, resolutionSequence_iso_over_invertibleLocus K F X π h0 ff hD.2.1 hCP hS hNE,
    pull_invertible_on_last_of_isResolutionOutput K F X π h0 hD.2.1 hCP hS⟩

theorem exceptional_cartier_supported_over_boundary (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS)
    (hLP : IsListedPiece ff (S.coarseSpace S.length) (resolvedList V La Mb af S)) :
    ResolvedListIsListedPiece K F X π ff V La af Mb S := by
  refine ⟨fun i hi => ?_, hLP, isEffective_resolvedList_of_isEffective K F X π h0 ff hD hCP hS⟩
  obtain ⟨hC, hE⟩ := isCartierOn_exceptional_of_isResolutionOutput K F X π h0 hCP hS i hi
  exact ⟨hC, hE, exceptional_trivial_offB K F X π h0 ff hD hCP hS hNE i hi,
    exceptional_trivial_over_invertibleLocus K F X π h0 ff hD.2.1 hCP hS hNE i hi⟩

end Foliation.AllRanks.Global.FieldCriterion
