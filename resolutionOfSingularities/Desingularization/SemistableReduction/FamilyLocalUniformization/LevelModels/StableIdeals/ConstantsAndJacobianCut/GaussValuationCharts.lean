import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ChartHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.PreparedChartOfLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GaussExtensionLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ChartOnPushedGaussExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.CutOutByMinors.CommonCenterOfGaussExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.DescendedRegularChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableChartOnGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.TorusExpansionOfCoeffSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodModelOfInvariantChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ExtensionsAndTori
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelOfLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.InvariantFieldSeparatingBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SmallFiberBallInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledBallsAndStandardEtale
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PushedValuation
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem exists_preparedChart : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsPreparedChartImplication.{u} := fun _ _ _ _ _ _ _ _ L LB _ S0 hInvariantFieldPushedVal n hK =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsPreparedChart_of_localUniformization n L.base LB.valuation_point L.seriesExpansion_exists S0.gr S0.algW S0.reg hInvariantFieldPushedVal.invariantFieldSeparatingBasis hInvariantFieldPushedVal.translationBallInvariant
    hInvariantFieldPushedVal.ballStd hInvariantFieldPushedVal.pushedValuationInvariant hK

theorem exists_gaussExtension_lift : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGaussExtensionLiftImplication.{u} := fun _ _ _ _ _ _ _ _ L _ Lv S0 hGaussBall hInvariantFieldPushedVal =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsGaussExtensionLift_of_gaussExtensionProperties L.base hGaussBall.ballCar hInvariantFieldPushedVal.pushEx S0.gext S0.reg hGaussBall.ballGaussPointProperties S0.gr L.hSeriesHomExtension
    Lv.transLev

theorem exists_chart_on_pushedGaussExtension : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartOnPushedGaussExtensionImplication.{u} := fun _ _ _ _ _ _ _ _ L _ Lv S0 hTo n hToricRefinement =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsChartOnPushedGaussExtension n hToricRefinement hTo S0.gext S0.algW L.hSeriesHomExtension L.base Lv.levEx

theorem exists_commonCenter_of_gaussExtensions : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCommonCenterOfGaussExtensionsImplication.{u} := fun _ _ _ _ _ _ _ _ L LB _ S0 =>
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.SemistableBlowups.existsCommonCenterOfGaussExtensions L.base S0.gext L.keep LB.gauss

theorem exists_descended_regularChart : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsDescendedRegularChartImplication.{u} := fun _ _ _ _ _ _ _ _ L _ S0 S2 =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsDescendedRegularChart L.base S0.reg S2.keepDown S2.chartFromBlowup

theorem exists_stableChart_on_gaussExtension : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsStableChartOnGaussExtensionImplication.{u} :=
  fun _ _ _ _ _ _ _ _ L LB _ S0 hUE hLU hDG n hPE hUC =>
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsStableChartOnGaussExtension n hPE hUE hUC hLU hDG S0.reg S0.gext L.base L.keep LB.gauss L.seriesExpansion_exists

theorem torus_of_cube_isProduct : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TorusOfCubeIsProductImplication.{u} := fun _ _ _ _ _ _ _ _ L LB _ =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.torusExpansionProperties_of_coeffSpanProperties LB.tor L.seriesExpansion_exists L.hSeriesHomExtension

theorem exists_goodModel_of_invariantChart : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsGoodModelOfInvariantChartImplication.{u} := fun _ _ _ _ _ _ _ _ L LB S0 S2 =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsGoodModelOfInvariantChart L.base LB.idls LB.valuation_point LB.model LB.chainProperties S2.chartFromBlowup S2.modelAt S0.reg

theorem logCoordinates_or_cube : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LogCoordinatesOrCubeImplication.{u} :=
  fun _ _ _ _ _ _ _ _ L LB _ S0 S2 CL hTC hKM n hStableChart =>
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.of_existsStableChartOnGaussExtension n L.base LB.idls LB.normalizedBlowup_properties LB.valuation_point LB.model LB.var L.existsUniqueGaussPoint L.gaussPointSeparation CL.gaussPointProperties
      LB.chainProperties LB.chainLifts' S2.pDataAt CL.torSplit hStableChart hTC hKM
      S0.gext S0.gaussCube S0.cubeCen S2.rhoF L.famL

theorem exists_seeingModel_of_logCoordinates : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingModelOfLogCoordinatesImplication.{u} := fun _ _ _ _ _ _ _ _ _ LB CL st =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsSeeingModelOfLogCoordinates st CL.locusIdl CL.modelUp CL.seeCalc CL.locKeep CL.stableOps
    CL.locEx LB.var LB.idls LB.normalizedBlowup_properties CL.nbl2 LB.valuation_point LB.model

theorem exists_seeingModel_of_cube : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsSeeingModelOfCubeImplication.{u} := fun _ _ _ _ _ _ _ _ L _ CL st =>
  Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.existsSeeingModelOfCube L.standardTowerProperties L.famL L.calcu CL.sysEx CL.pSlice
    (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.existsNearbyBoundingIdealOfRankOfCodim_of_forAllFrames _ st)

theorem invariantFieldAndPushedValuationProperties : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.InvariantFieldAndPushedValuationPropertiesForAllValuedGrounds.{u} := fun p _ kk _ _ _ g _ L _ _ S0 => by
  have : CharP g.Eb p := charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.invariantFieldSeparatingBasis_of_coeffSpanProperties g.vE p L.seriesExpansion_exists, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.smallFiberBallInvariant_of_weightedBoundProperties g.vE S0.gr L.hSeriesHomExtension,
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.existsBallAndStandardEtale g.Eb,
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.existsPushedValuation_of_weightedBoundProperties g.Eb S0.gr L.seriesExpansion_exists L.hSeriesHomExtension L.base,
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.pushedValuationInvariant_of_weightedBoundProperties g.Eb S0.gr L.seriesExpansion_exists L.hSeriesHomExtension⟩

theorem gaussValuationCharts_of_cubeSystem_of_pushForwardBall (hL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SeriesAndTowerPropertiesForAllValuedGrounds.{u}) (hChartAndBlowup : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartAndBlowupPropertiesForAllValuedGrounds.{u}) (hLv : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FieldOfDefinitionPropertiesForAllValuedGrounds.{u})
    (hCubeSystemBasic : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.CubeSystemBasicPropertiesForAllValuedGrounds.{u}) (hToricRefinement : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ToricRefinementImplication.{u}) (hModelsFromCharts : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelsFromChartsPropertiesForAllValuedGrounds.{u})
    (hFullValuation : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FullValuationPropertiesForAllValuedGrounds.{u}) (hCL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartLemmaHypothesesForAllValuedGrounds.{u}) (hE : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalUniformizationAtTorusInvariantImplication.{u}) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GaussValuationChartsOfHypotheses.{u} (fun _ _ g => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GroundExistsChartAfterGaussExtension g) :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartsAtValuation_of_chartLemmaHypotheses hL hChartAndBlowup hLv hCubeSystemBasic hToricRefinement hModelsFromCharts hFullValuation hCL Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.invariantFieldAndPushedValuationProperties hE Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_preparedChart Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_gaussExtension_lift
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_chart_on_pushedGaussExtension Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_commonCenter_of_gaussExtensions Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_descended_regularChart Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_stableChart_on_gaussExtension Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.torus_of_cube_isProduct
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_goodModel_of_invariantChart Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logCoordinates_or_cube Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_seeingModel_of_logCoordinates Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_seeingModel_of_cube

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
