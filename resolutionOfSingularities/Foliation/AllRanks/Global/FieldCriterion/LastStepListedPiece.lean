import Foliation.AllRanks.Global.FieldCriterion.ExtendedListOnLastStep
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceCriteria

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def HasClosedPointBelow (Y : Model k K) : Prop := ∀ R ∈ Y, ∃ x, IsClosedPointIn Y x ∧ x ≤ R

def FieldCriterionHypothesesAt (ff : FrameData K F X π) (Y : Model k K) (La : DivisorList k K) : Prop :=
  ∀ x : Subalgebra k K, IsClosedPointIn Y x → ∀ h : Fin La.length → K, IsLocalEquationsAt La x h →
    ∃ N : InvariantIdeals.EtaleNeighborhood K Y, N.LiesOver x ∧ ∃ Bx : Subalgebra k E,
      InvariantIdeals.IsGoodAdmissibleCover K F N.etaleRing Bx (piGens K X π N.piece) ∧
      InvariantIdeals.fractionFieldIn Bx ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff La h

theorem exists_isLocalEquationsAt {V : Model k K} {La : DivisorList k K} (hC : ∀ a, IsCartierOn V (La.divisor a))
    {x : Subalgebra k K} (hx : x ∈ V) : ∃ h : Fin La.length → K, IsLocalEquationsAt La x h := by
  choose A hA hxA hAV g hg0 hg using fun a => hC a x hx
  exact ⟨g, fun a => ⟨hg0 a, hg a x (hxA a)⟩⟩

theorem isListedPiece_of_fieldCriterionHypothesesAt (h0 : FoliationSetting K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π) (hL0a : ListedPieceOfGoodStarCover K F X π)
    (ff : FrameData K F X π) {Y : Model k K} {La : DivisorList k K} (hL : IsFrameList ff Y La)
    (hCB : HasClosedPointBelow K Y) (hRF : FieldCriterionHypothesesAt K F X π ff Y La) : IsListedPiece ff Y La := by
  have : CharZero k := h0.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  refine hL0a h0 ff Y La hL fun R hR => ?_
  obtain ⟨x, hx, hxR⟩ := hCB R hR
  obtain ⟨h, hh⟩ := exists_isLocalEquationsAt K (fun a => (hL.2 a).1) hx.1
  obtain ⟨A, hA, hxA, hG⟩ := hL2 h0 ff Y La hL x hx h hh (hRF x hx h hh)
  have hv : IsNormalVariety Y := isNormalVariety_of_isFrameOpen K F X π ff hL.1 ⟨R, hR⟩
  have hAx : A ≤ x := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hxA).2.1
  have hRA : R ∈ spec A := (ChartProperties.normalVarietyProperties k).chart_mem hv hA.2.1 hR (le_trans hAx hxR)
  exact ⟨A, h, hA, hRA, isFoliationGoodProjective_of_isGood hG⟩

theorem lastStep_isListedPiece_of_fieldCriterionHypothesesAt (h0 : FoliationSetting K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π) (hL0a : ListedPieceOfGoodStarCover K F X π)
    (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (hCB : HasClosedPointBelow K (S.coarseSpace S.length))
    (hRF : FieldCriterionHypothesesAt K F X π ff (S.coarseSpace S.length) (resolvedList V La Mb af S)) :
    IsListedPiece ff (S.coarseSpace S.length) (resolvedList V La Mb af S) :=
  isListedPiece_of_fieldCriterionHypothesesAt K F X π h0 hL2 hL0a ff (isFrameList_resolvedList K F X π h0 ff hD hCP hS hNE) hCB hRF

theorem lastStepListedPiece_of_fieldCriterionHypothesesAt (h0 : FoliationSetting K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π) (hL0a : ListedPieceOfGoodStarCover K F X π)
    (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (hCB : HasClosedPointBelow K (S.coarseSpace S.length))
    (hRF : FieldCriterionHypothesesAt K F X π ff (S.coarseSpace S.length) (resolvedList V La Mb af S)) :
    ResolvedListIsListedPiece K F X π ff V La af Mb S :=
  exceptional_cartier_supported_over_boundary K F X π h0 ff hD hCP hS hNE (lastStep_isListedPiece_of_fieldCriterionHypothesesAt K F X π h0 hL2 hL0a ff hD hCP hS hNE hCB hRF)

end Foliation.AllRanks.Global.FieldCriterion
