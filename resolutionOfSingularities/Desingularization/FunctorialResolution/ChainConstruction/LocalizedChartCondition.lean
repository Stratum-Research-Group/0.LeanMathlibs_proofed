import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.FunctorialResolution.ChainConstruction.DoubleChartLocalization
import Desingularization.FunctorialResolution.LocalizedCharts.UnitChartAvoidingPrime
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

theorem localizedChartCondition_of_chartLocalization (hXX : DoubleChartLocalization.{u}) : RefinedChartLocality.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hFF hP mc cc
    hspan hnzd mn nnG hN hT
  exact Desingularization.FunctorialResolution.LocalizedCharts.localizedChartCondition_of hXX k A K hft hred 𝔠 IS Q s e hR mc cc hspan hnzd mn nnG hN hT

theorem localizedChartCondition : RefinedChartLocality.{u} := localizedChartCondition_of_chartLocalization double_chart_localization

end Desingularization.FunctorialResolution.ChainConstruction
