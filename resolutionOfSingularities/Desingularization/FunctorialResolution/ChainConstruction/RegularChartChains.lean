import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.FunctorialResolution.ChainConstruction.NormalizedChartGenerators
import Desingularization.FunctorialResolution.ChainConstruction.LocalizedChartCondition
import Desingularization.FunctorialResolution.ValuativeIdealBounds.ValuativeGenerators
import Desingularization.FunctorialResolution.ChainConstruction.FiniteIntegralClosure
import Desingularization.FunctorialResolution.ValuativeIdealBounds.BoundAttained
import Desingularization.FunctorialResolution.ChainConstruction.RegularIdealDescent
import Desingularization.FunctorialResolution.ChainConstruction.DoubleChartLocalization
import Desingularization.FunctorialResolution.BlowupChartFiniteness.Gluing
import Desingularization.FunctorialResolution.PointLifting.GradedPowers
import Desingularization.FunctorialResolution.ChainConstruction.RegularChartConditions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBounds
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

def ArcRegularityFromLocalGluing : Prop := TubeChartLocalization.{u} → ValuationBoundGluing.{u} → NormalizedChartRegularity.{u}

def LaurentChartsGlue : Prop := NormalizedChartIsoFractions.{u} → RegularChartAtParameter.{u} → RegularNormalizedChart.{u}

theorem regularity_descends_of_steps (h2 : Desingularization.FunctorialResolution.BlowupChartFiniteness.BoundedSetLocalizesOnGeneratorChart.{u}) (h1 : RegularNormalizedChart.{u}) : RegularityDescends.{u} := by
  unfold RegularityDescends
  intro k _ _ _ p _ _ A K _ _ _ _ _ hFT hRed 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _
  intros
  refine ⟨?_, ?_⟩
  · apply h2 k p A K hFT hRed 𝔠 IS Q q m S T6 hρ F ι Λ <;> assumption
  · intro j hj hjnz Pp _ hle
    apply h1 k p A K hFT hRed 𝔠 IS Q q m S T6 hρ F ι Λ <;> assumption

theorem third_generators_of_attainment_and_overlap (hA : Desingularization.FunctorialResolution.ValuativeIdealBounds.BoundAttainedOnRefinedCharts.{u}) (hO : Desingularization.FunctorialResolution.ValuativeIdealOverlaps.SpansAgreeOnOverlaps.{u}) :
    Desingularization.FunctorialResolution.ValuativeIdealBounds.BoundAttainedAndSpansAgree.{u} := by
  unfold Desingularization.FunctorialResolution.ValuativeIdealBounds.BoundAttainedAndSpansAgree
  intro k _ _ _ p _ _ A K _ _ _ _ _ hFT hRed 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _
  intros
  exact ⟨by apply hA k p A K hFT hRed 𝔠 IS Q q m S T6 hρ F ι Λ <;> assumption, by apply hO k p A K hFT hRed 𝔠 IS Q q m S T6 hρ F ι Λ <;> assumption⟩

theorem regularity_descends_of_arc_regularity (hF : NormalizedChartRegularity.{u}) (hDe : Desingularization.FunctorialResolution.ValuativeIdealBounds.PsiIdealDescends.{u}) (hXg : Desingularization.FunctorialResolution.BlowupChartFiniteness.GeneratorChartFG.{u})
    (h1 : RegularNormalizedChart.{u}) : RegularityDescends.{u} := by
  have hAtt := Desingularization.FunctorialResolution.ValuativeIdealBounds.boundAttainedOnGeneratorChart hF hDe
  have hLoc := Desingularization.FunctorialResolution.BlowupChartFiniteness.boundedSetLocalizesOnGeneratorChart_of hAtt
    Desingularization.FunctorialResolution.PointLifting.points_lift_to_normalized_chart hXg
  exact regularity_descends_of_steps hLoc h1

theorem regular_chart_chain_of_arc_regularity (hF : NormalizedChartRegularity.{u}) (hDe : Desingularization.FunctorialResolution.ValuativeIdealBounds.PsiIdealDescends.{u}) (hXg : Desingularization.FunctorialResolution.BlowupChartFiniteness.GeneratorChartFG.{u})
    (h1 : RegularNormalizedChart.{u}) : ExistsGoodChain.{u} := by
  have hD : RegularityDescends.{u} := regularity_descends_of_arc_regularity hF hDe hXg h1
  have hSpan := Desingularization.FunctorialResolution.ValuativeIdealOverlaps.spansAgreeOnOverlaps_of_regularDescent hD
  have hBound := Desingularization.FunctorialResolution.ValuativeIdealBounds.boundAttained hD hF hDe
  have hSecond := Desingularization.FunctorialResolution.ValuativeIdealBounds.exists_valuative_generators_of_core
    integralClosure_fg (third_generators_of_attainment_and_overlap hBound hSpan)
  exact exists_good_chain_of_generators_and_regularity exists_normalized_chart_generators localizedChartCondition hSecond
    (regularity_of_local_descent double_chart_localization hD)

theorem regular_chart_chain_of_gluing_steps (gF : ArcRegularityFromLocalGluing.{u}) (gA : LaurentChartsGlue.{u}) (hV : ValuationBoundGluing.{u}) (hL : TubeChartLocalization.{u})
    (hDe : Desingularization.FunctorialResolution.ValuativeIdealBounds.PsiIdealDescends.{u}) (hXi : NormalizedChartIsoFractions.{u}) (hA1 : RegularChartAtParameter.{u}) (hXg : Desingularization.FunctorialResolution.BlowupChartFiniteness.GeneratorChartFG.{u}) :
    ExistsGoodChain.{u} := by
  exact regular_chart_chain_of_arc_regularity (gF hL hV) hDe hXg (gA hXi hA1)

end Desingularization.FunctorialResolution.ChainConstruction
