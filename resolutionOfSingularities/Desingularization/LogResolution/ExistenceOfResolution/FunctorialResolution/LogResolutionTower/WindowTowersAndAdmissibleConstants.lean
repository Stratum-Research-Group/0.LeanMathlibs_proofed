import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsFromCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ImagePointConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ReductionToImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.DistinguishedPrimes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BallsTubesAndWindowUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.CentersLogLiftsAndTiltPairs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetMovesAndBallTransport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.MoveGeometryFromCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.NaturalMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MoveGeometryReduction.ReductionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PushForwardOfNearbyPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.FiberConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictJetPsiPositivity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdealExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceOnNaturalCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.CorrespondenceReading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReadingOnReductionRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.TubePartnersAndJetRegions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UpwardRunPullback.TubeStagesAndPullbackComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupsAndChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.InvarianceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.StrictImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerCartier.TowerNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerConstruction.StageSequences
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowersAndAdmissibleConstants
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.pow_le_jet_ideals_mul (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairBound p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.jet_ideal_pair_bound_of_image_points <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.exists_image_chart_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.exists_image_chart_point _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.exists_image_chart_point q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.exists_image_chart_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_adapted_chart_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_adapted_chart_point _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_adapted_chart_point q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_adapted_chart_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jet_psi_pos (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LinearJetMinorNormPosOnStrictCharts p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jet_psi_pos_strict <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.independent_mod_jets
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.independent_mod_jets _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.independent_mod_jets q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.independent_mod_jets q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.exists_independent_parameters
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.exists_independent_parameters _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.exists_independent_parameters q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPositivity.exists_independent_parameters q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsSupOnBallsIdeal p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_supOnBallsIdeal <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_integrallyClosed_sup_ideal_on_chart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_integrallyClosed_sup_ideal_on_chart _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_integrallyClosed_sup_ideal_on_chart q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsIdeals.exists_integrallyClosed_sup_ideal_on_chart q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_exists (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerExists p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerExists_of_supOnBalls <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.supOnBallsIdealBallStable
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.supOnBallsIdealBallStable _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.supOnBallsIdealBallStable q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.supOnBallsIdealBallStable q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_sup_on_balls_ideal q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.window_tower_comap_isEffectiveCartier (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.windowTowerComapIsEffectiveCartier_of_strictCharts <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerDistanceBound.tower_distance_lt_of_same_center
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerDistanceBound.tower_distance_lt_of_same_center _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerDistanceBound.tower_distance_lt_of_same_center q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerDistanceBound.tower_distance_lt_of_same_center q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.admissible_constants_exist (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.AdmissibleConstantsExist p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.admissibleConstantsExist_of_tilts <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.exists_strict_chart_near_boundary_point q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ball_stable_window_ideal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealBallStable p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.window_ideal_ball_stable_of_root_tilt_ideal <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.towerNormsConstantOnBalls q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltIdealOnEveryStrictChart q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootIndex_of_chartUntiltPoint
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootIndex_of_chartUntiltPoint _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootIndex_of_chartUntiltPoint q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.two_le_rootIndex_of_chartUntiltPoint q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.exists_chart_points_of_dist_lt_one (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointPullback.NearbyChartPointsPushForward p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.nearby_chart_points_push_forward_of_chart_hom <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.chart_points_compatible_under_windowDataHoms
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.chart_points_compatible_under_windowDataHoms _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.chart_points_compatible_under_windowDataHoms q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.chart_points_compatible_under_windowDataHoms q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.ball_transport_between_charts q

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowersAndAdmissibleConstants
