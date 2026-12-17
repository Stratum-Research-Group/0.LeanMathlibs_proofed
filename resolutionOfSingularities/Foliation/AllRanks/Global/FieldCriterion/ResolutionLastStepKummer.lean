import Foliation.AllRanks.Global.FieldCriterion.ResolutionCoverFromBridge
import Foliation.AllRanks.Global.FieldCriterion.KummerEtaleness

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem lastStepNormalizedBlowup_of_invariantLocalizationHasGoodCover_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (hBr : InvariantLocalizationHasGoodCover K F X π)
    (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    (hK : IsKummerChartSystem K F X π ff V La af Mb CS) {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S :=
  lastStepNormalizedBlowup_of_invariantLocalizationHasGoodCover K F X π h0 hBr ff hD hCP hS (nEOver_of_isKummerChartSystem_of_trivializedAffineKummerData K F X π h0 hKD ff hD hK)

theorem lastStepListedPiece_of_fieldCriterionHypothesesAt_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π)
    (hL0a : ListedPieceOfGoodStarCover K F X π) (ff : FrameData K F X π) {V : Model k K} {La : DivisorList k K}
    {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb) {CS : Stages.ChartSystem k E K}
    (hK : IsKummerChartSystem K F X π ff V La af Mb CS) {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S)
    (hRF : FieldCriterionHypothesesAt K F X π ff (S.coarseSpace S.length) (resolvedList V La Mb af S)) :
    ResolvedListIsListedPiece K F X π ff V La af Mb S :=
  lastStepListedPiece_of_isAlgClosed K F X π h0 hL2 hL0a ff hD hCP hS (nEOver_of_isKummerChartSystem_of_trivializedAffineKummerData K F X π h0 hKD ff hD hK) hRF

end Foliation.AllRanks.Global.FieldCriterion
