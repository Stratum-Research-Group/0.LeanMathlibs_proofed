import Desingularization.FunctorialResolution.SetupOverBase.NearPrime
import Desingularization.FunctorialResolution.SetupOverBase.QuotientSmoothness
import Desingularization.FunctorialResolution.SmoothLocus.SmoothNeighborhood
import Desingularization.FunctorialResolution.SmoothLocus.FrobeniusImage
import Desingularization.FunctorialResolution.SetupOverBase.FractionRingMaps
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.DimensionDecomposition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.JetGroupoidExistence.QuotientSections
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartParameter.ChartParameter
import Desingularization.FunctorialResolution.SetupOverBase.ReesTubeSetup
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBound.PieceDimensionBound
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.JetsUnderLocalization
import Desingularization.FunctorialResolution.JetGroupoidPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.UniformDifferentialBounds.UniformDifferentialBounds
import Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.SmoothOffBaseChange
import Desingularization.FunctorialResolution.SetupOverBase.BasisChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderEtaleNeighborhoods.JetsUnderEtaleNeighborhoods
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

private theorem towerSetupOverBase_of_towerConditions (hNblB : TowerNormalizedBlowupSmoothOff.{u})
    (hNzd : TowerIdealsHaveNonZeroDivisors.{u}) : Desingularization.FunctorialResolution.TowerSetupOverBase.{u} := by
  open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness
    Desingularization.FunctorialResolution.GroupoidSmoothness.Rees in
  have hJet : ReesTubeSetupFromJetData.{u} :=
    reesTubeSetupFromJetData exists_rees_data_principal_on_charts jets_transfer_to_localization
      uniform_chart_bounds_and_jet_chart_bounds.2 relativeDimension_of_piece_le SmoothLocus.frobeniusImageLocalizes
      basisChartConditions
  open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness
    Desingularization.FunctorialResolution.GroupoidSmoothness.Rees in
  have hNear : ReesTubeSetupNearPrime.{u} :=
    reesTubeSetupNearPrime_of_ingredients hJet exists_rees_data_principal_on_charts
      exists_etale_neighborhood_with_jets exists_jet_groupoid_presentation uniform_chart_bounds_and_jet_chart_bounds.1
      (DimensionDecomposition.relativeDimensionDecomposition_of_smooth normalBirees_smooth_away_from_chartVariable)
      ChartDimension.relativeDimensionCanonical exists_presentation_degree_bound
      JetGroupoidExistence.section_reduces_to_quotient normalizedBlowupSmoothOffBaseChange
      quotientSmoothOfSmoothMap SmoothLocus.smoothNeighborhoodOfPrime frobeniusImageSmooth
      relDimOverZeroLocalization reesDataMapsGraded flatInducesFractionRingMap
  exact setupOverBase_of_ringStage hNear hNblB hNzd

theorem setupOverBase_of_ingredients (hSE3 : Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist.{u}) (hSE3L : Desingularization.FunctorialResolution.ProofSteps.JetDataLocalizes.{u}) (hSE4 : Desingularization.FunctorialResolution.JetGroupoidDataAfterLocalization.{u})
    (hSE5a : Desingularization.FunctorialResolution.ProofSteps.UniformFittingBounds.{u}) (hSE5 : Desingularization.FunctorialResolution.ProofSteps.BlowupChartsSmooth.{u}) (hNblB : TowerNormalizedBlowupSmoothOff.{u}) (hNzd : TowerIdealsHaveNonZeroDivisors.{u})
    (hNblS : NormalizedBlowupSmoothOffBaseChange.{u}) (hBC : BasisChartConditions.{u}) : Desingularization.FunctorialResolution.TowerSetupOverBase.{u} := by
  exact towerSetupOverBase_of_towerConditions hNblB hNzd

theorem setupOverBase_of_reesCharts (hSE3 : Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist.{u}) (hSE5a : Desingularization.FunctorialResolution.ProofSteps.UniformFittingBounds.{u}) (hSE5 : Desingularization.FunctorialResolution.ProofSteps.BlowupChartsSmooth.{u})
    (hNblB : TowerNormalizedBlowupSmoothOff.{u}) (hNzd : TowerIdealsHaveNonZeroDivisors.{u}) (hNblS : NormalizedBlowupSmoothOffBaseChange.{u}) (hBC : BasisChartConditions.{u}) :
    Desingularization.FunctorialResolution.TowerSetupOverBase.{u} := by
  exact towerSetupOverBase_of_towerConditions hNblB hNzd

theorem setupOverBase_of_smoothCharts (hSE3 : Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist.{u}) (hNblB : TowerNormalizedBlowupSmoothOff.{u}) (hNzd : TowerIdealsHaveNonZeroDivisors.{u})
    (hNblS : NormalizedBlowupSmoothOffBaseChange.{u}) (hBC : BasisChartConditions.{u}) : Desingularization.FunctorialResolution.TowerSetupOverBase.{u} := by
  exact towerSetupOverBase_of_towerConditions hNblB hNzd

theorem setupOverBase_of_basisCharts (hSE3 : Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist.{u}) (hNblB : TowerNormalizedBlowupSmoothOff.{u}) (hNzd : TowerIdealsHaveNonZeroDivisors.{u})
    (hBC : BasisChartConditions.{u}) : Desingularization.FunctorialResolution.TowerSetupOverBase.{u} := by
  exact towerSetupOverBase_of_towerConditions hNblB hNzd

theorem setupOverBase_of_etaleCoordinates (hSE3 : Desingularization.FunctorialResolution.ProofSteps.EtaleJetNeighborhoodsExist.{u}) (hNblB : TowerNormalizedBlowupSmoothOff.{u}) (hNzd : TowerIdealsHaveNonZeroDivisors.{u}) :
    Desingularization.FunctorialResolution.TowerSetupOverBase.{u} := by
  exact towerSetupOverBase_of_towerConditions hNblB hNzd

theorem setupOverBase_of_baseConditions (hNblB : TowerNormalizedBlowupSmoothOff.{u}) (hNzd : TowerIdealsHaveNonZeroDivisors.{u}) : Desingularization.FunctorialResolution.TowerSetupOverBase.{u} := by
  exact towerSetupOverBase_of_towerConditions hNblB hNzd

end Desingularization.FunctorialResolution.SetupOverBase
