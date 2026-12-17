import Foliation.AllRanks.Global.FieldCriterion.ResolutionChain
import Foliation.AllRanks.Global.FieldCriterion.IsomorphismAndExceptionalAssembly

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem principal_on_om_of_eq_nbl (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {af : IdealSheaf k K}
    {Mb : DivisorList k K} (haf : IsCoherentIdeal V af) {CS : Stages.ChartSystem k E K} {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) {a : IdealSheaf k K} (ha : IsCoherentIdeal V a) (hYa : S.coarseSpace S.length = normalizedBlowup V a) :
    ∀ R ∈ invertibleLocus V af Mb, ∃ g : K, g ≠ 0 ∧ a R = spanIn R {g} := by
  have : IsAlgClosed k := h0.1
  intro R hR
  have hRY := (mem_resolutionSequence_of_mem_invertibleLocus K F X π h0 ff haf hCP hS hNE R hR S.length le_rfl).1
  rw [hYa] at hRY
  obtain ⟨-, hX, -, ⟨W, hW, hVW⟩, -⟩ := hCP
  have hv : IsNormalVariety V := isNormalVariety_of_openIn_model hX hW hVW ⟨R, hR.1⟩
  obtain ⟨g, hg0, hg⟩ := pull_principal_of_mem_nbl hv ha hRY
  exact ⟨g, hg0, by rw [← (ChartProperties.idealSheafAxioms k).pull_self hv ha hR.1]; exact hg⟩

def LastStepNormalizedBlowupInvertible (ff : FrameData K F X π) (V : Model k K) (af : IdealSheaf k K) (Mb : DivisorList k K) (S : Stages.ResolutionSequence k E K) :
    Prop :=
  IsPreGoodPiece K F X π ff (S.coarseSpace S.length) ∧
    (∃ a : IdealSheaf k K, IsCoherentIdeal V a ∧ IsCosupportedIn V a (pullback ff.model ff.β) ∧
      (∀ R ∈ invertibleLocus V af Mb, ∃ g : K, g ≠ 0 ∧ a R = spanIn R {g}) ∧ S.coarseSpace S.length = normalizedBlowup V a) ∧
    Curves.GlobalStep.tube ff.model ff.β (S.coarseSpace S.length) = Curves.GlobalStep.tube ff.model ff.β V ∧
    (∀ R ∈ invertibleLocus V af Mb, R ∈ S.coarseSpace S.length ∧ ∀ R' ∈ S.coarseSpace S.length, Dominates R' R → R' = R) ∧
    ∀ R ∈ S.coarseSpace S.length, ∃ g : K, g ≠ 0 ∧ pullback V af R = spanIn R {g}

theorem lastStepNormalizedBlowupInvertible_of_preGood (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (hPG : InvariantIdeals.IsPreGood K F (pullback X π) (S.coarseSpace S.length)) :
    LastStepNormalizedBlowupInvertible K F X π ff V af Mb S := by
  obtain ⟨hO, hT, a, ha, hac, hYa⟩ := resLast_isFrameOpen_eq_nbl K F X π h0 ff hD hCP hS hNE
  exact ⟨⟨hO, hPG⟩, ⟨a, ha, hac, principal_on_om_of_eq_nbl K F X π h0 ff hD.2.1 hCP hS hNE ha hYa, hYa⟩, hT,
    resolutionSequence_iso_over_invertibleLocus K F X π h0 ff hD.2.1 hCP hS hNE, pull_invertible_on_last_of_isResolutionOutput K F X π h0 hD.2.1 hCP hS⟩

end Foliation.AllRanks.Global.FieldCriterion
