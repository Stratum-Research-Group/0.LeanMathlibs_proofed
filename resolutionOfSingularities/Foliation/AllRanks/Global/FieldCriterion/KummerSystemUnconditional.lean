import Foliation.AllRanks.Global.FieldCriterion.KummerSystemZClause
import Foliation.AllRanks.Global.EtaleSpreading.TrivialisedAffineKummerData

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem nEOver_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) :
    ∀ R ∈ Stages.nonEtaleLocus K CS (normalizedBlowup V af), ∀ R₀ ∈ V, Dominates R R₀ → R₀ ∉ invertibleLocus V af Mb ∧ ff.IsOverResidualLocus R₀ :=
  nEOver_of_isKummerChartSystem_of_trivializedAffineKummerData K F X π h0 EtaleSpreading.isKummerDatum_of_trivAffine ff hD hK

theorem blowupKummerCover_of_exists_coveredPair (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    (hEx : ∃ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS ∧
      Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) :
    BlowupIsCoveredPair K F X π ff V La af Mb :=
  blowupKummerCover_of_exists_coveredPair_of_trivializedAffineKummerData K F X π h0 EtaleSpreading.isKummerDatum_of_trivAffine ff hD hEx

theorem blowupKummerCover_of_exists_smooth_cover (h0 : FoliationSetting K F X π) (ff : FrameData K F X π)
    {V : Model k K} {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    (hEx : ∃ CS : Stages.ChartSystem k E K, IsKummerChartSystem K F X π ff V La af Mb CS ∧
      (∀ R ∈ normalizedBlowup V af, ∃ c, ∃ Q : Ideal (CS.chart c), Q.IsPrime ∧ Stages.LiesOverPoint K (CS.chart c) Q R) ∧
      CoveredPairSeparated K (normalizedBlowup V af) CS) :
    BlowupIsCoveredPair K F X π ff V La af Mb := by
  obtain ⟨CS, hK, hCov, hSep⟩ := hEx
  exact blowupKummerCover_of_exists_coveredPair K F X π h0 ff hD ⟨CS, hK,
    isCoveredPair_of_isKummerChartSystem_of_cover_of_separated K F X π h0 EtaleSpreading.isKummerDatum_of_trivAffine ff hD hK hCov hSep⟩

end Foliation.AllRanks.Global.FieldCriterion
