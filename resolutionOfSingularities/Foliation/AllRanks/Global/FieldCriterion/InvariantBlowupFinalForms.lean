import Foliation.AllRanks.Global.FieldCriterion.CentreIsDivisorFromDVR
import Foliation.AllRanks.Global.FieldCriterion.NormalizedBlowupComposition
import Foliation.AllRanks.Global.LocalGoodness.PiPrincipalNearPoints
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem exists_resLast_eq_nbl_nbl_of_nonEtaleLocusOver (hS : FoliationSetting K F X π) (ff : FrameData K F X π)
    (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K) (Mb : DivisorList k K) (hD : ListedBlowupData K F X π ff V La af Mb)
    (CS : Stages.ChartSystem k E K) (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS)
    (S : Stages.ResolutionSequence k E K) (hSo : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) (hNE : NonEtaleLocusOver K F X π ff V af Mb CS) :
    ∃ i : IdealSheaf k K, IsCoherentIdeal (normalizedBlowup V af) i ∧ IsCosupportedIn (normalizedBlowup V af) i (pullback ff.model ff.β) ∧
      (∀ R ∈ normalizedBlowup V af, (∃ R₀ ∈ invertibleLocus V af Mb, Dominates R R₀) → (1 : K) ∈ i R) ∧
      S.coarseSpace S.length = normalizedBlowup (normalizedBlowup V af) i :=
  exists_resLast_eq_nbl_nbl_of_normalizedBlowupCompositionTrivial K F X π (normalizedBlowupCompositionTrivial K F X π) hS ff V La af Mb hD CS hCP S hSo hNE

theorem resolutionForListsInvariance_of_listedPieceGoodCover_of_valuativeProperOnEtaleCharts_of_localizationAtCentreIsDVR (hb : ListedPieceLocallyGoodCover K F X π) (hEt : KummerChartIsEtaleChart K F X π) (hCh : ValuativeProperOnEtaleCharts K F X π)
    (hC : LocalizationAtCentreIsDVR K F X π)
    (hNEall : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
      (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
      IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
      NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionForListsInvariance K F X π :=
  resolutionForListsInvariance_of_localizationAtCentreIsDVR K F X π hb hEt hCh hC (normalizedBlowupCompositionTrivial K F X π) hNEall

theorem listedPiece_exists_goodCover : ListedPieceLocallyGoodCover K F X π :=
  exists_good_trivialisedAffine_of_isListedPiece K F X π goodStarLocal_holds EtaleSpreading.isKummerDatum_of_trivAffine

theorem resolutionForListsInvariance_of_kummerChartIsEtaleChart_of_valuativeProperOnEtaleCharts_of_localizationAtCentreIsDVR (hEt : KummerChartIsEtaleChart K F X π) (hCh : ValuativeProperOnEtaleCharts K F X π) (hC : LocalizationAtCentreIsDVR K F X π)
    (hNEall : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K) (af : IdealSheaf k K)
      (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
      IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
      NonEtaleLocusOver K F X π ff V af Mb CS) :
    ResolutionForListsInvariance K F X π :=
  resolutionForListsInvariance_of_listedPieceGoodCover_of_valuativeProperOnEtaleCharts_of_localizationAtCentreIsDVR K F X π (listedPiece_exists_goodCover K F X π) hEt hCh hC hNEall

end Foliation.AllRanks.Global.FieldCriterion
