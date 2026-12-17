import Foliation.AllRanks.Global.FieldCriterion.LastStepBlowupTrivialOnOm

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def ResolutionCoverAt (S : Stages.ResolutionSequence k E K) : Prop :=
  ∀ x ∈ S.coarseSpace S.length, ∃ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts S.length) B ∧
    ∃ Q : Ideal B, Q.IsPrime ∧ Stages.LiesOverPoint K B Q x ∧
    ∃ N : InvariantIdeals.EtaleNeighborhood K (S.coarseSpace S.length), N.LiesOver x ∧ N.etaleRing ≤ Stages.locE B Q ∧ ∃ A' : Subalgebra k E,
      InvariantIdeals.IsGoodAdmissibleCover K F N.etaleRing A' (InvariantIdeals.sectionsOnPiece K (pullback X π) N.piece) ∧
      InvariantIdeals.fractionFieldIn A' ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ InvariantIdeals.fractionFieldIn B

theorem isPreGood_of_resolutionCoverAt {S : Stages.ResolutionSequence k E K} (h : ResolutionCoverAt K F X π S) :
    InvariantIdeals.IsPreGood K F (pullback X π) (S.coarseSpace S.length) := by
  intro R hR
  obtain ⟨-, -, -, -, -, N, hN, -, A', hA', -⟩ := h R hR
  exact ⟨N, hN, A', hA'⟩

theorem lastStepNormalizedBlowup_of_resolutionCoverAt (h0 : FoliationSetting K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) (hRC : ResolutionCoverAt K F X π S) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S :=
  lastStepNormalizedBlowup_of_preGood K F X π h0 ff hD hCP hS hNE (isPreGood_of_resolutionCoverAt K F X π hRC)

end Foliation.AllRanks.Global.FieldCriterion
