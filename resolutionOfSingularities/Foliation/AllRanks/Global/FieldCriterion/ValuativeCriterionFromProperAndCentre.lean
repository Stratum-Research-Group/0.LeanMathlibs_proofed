import Foliation.AllRanks.Global.FieldCriterion.KummerChartIsEtaleChart

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem nonEtaleLocusOver_of_isKummerChartSystem_of_isCoveredPair : FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V : Model k K) (La : DivisorList k K)
    (af : IdealSheaf k K) (Mb : DivisorList k K), ListedBlowupData K F X π ff V La af Mb → ∀ CS : Stages.ChartSystem k E K,
      IsKummerChartSystem K F X π ff V La af Mb CS → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS →
      NonEtaleLocusOver K F X π ff V af Mb CS :=
  fun h0 ff _V _La _af _Mb hD _CS hK _ => nEOver_of_isKummerChartSystem K F X π h0 ff hD hK

theorem resolutionForListsInvariance_of_valuativeProperOnEtaleCharts_of_localizationAtCentreIsDVR (hCh : ValuativeProperOnEtaleCharts K F X π) (hC : LocalizationAtCentreIsDVR K F X π) : ResolutionForListsInvariance K F X π :=
  resolutionForListsInvariance_of_kummerChartIsEtaleChart_of_valuativeProperOnEtaleCharts_of_localizationAtCentreIsDVR K F X π (kummerChart_isEtaleChart_of_trivAffine K F X π) hCh hC (nonEtaleLocusOver_of_isKummerChartSystem_of_isCoveredPair K F X π)

end Foliation.AllRanks.Global.FieldCriterion
