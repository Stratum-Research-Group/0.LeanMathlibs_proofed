import Foliation.AllRanks.Global.FieldCriterion.KummerSystemExistence

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def BlowupCoveredPairSeparated (_X : Model k K) (_π : IdealSheaf k K) (V : Model k K) (af : IdealSheaf k K) (CS : Stages.ChartSystem k E K) :
    Prop :=
  CoveredPairSeparated K (normalizedBlowup V af) CS

theorem blowupKummerCover_of_forall_separated (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    (hH : ∀ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS → BlowupCoveredPairSeparated K X π V af CS) :
    BlowupIsCoveredPair K F X π ff V La af Mb := by
  obtain ⟨CS, hK, hCov⟩ := exists_isKummerChartSystem_covering_nbl K F X π h0 ff hD
  exact blowupKummerCover_of_exists_smooth_cover K F X π h0 ff hD ⟨CS, hK, hCov, hH CS hK⟩

end Foliation.AllRanks.Global.FieldCriterion
