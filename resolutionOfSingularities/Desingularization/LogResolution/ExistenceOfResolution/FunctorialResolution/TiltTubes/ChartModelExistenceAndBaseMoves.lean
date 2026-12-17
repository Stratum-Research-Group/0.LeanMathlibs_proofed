import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.ExistenceOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ChartModelsAndCodimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ModelTiesAndLogLiftRefinement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StepsOverBaseAndPointTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowIdealMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.EtaleChartDistance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SupOnBallsPullback.BallSurjectivityCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SurjectivityOfBallPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.CartierNormConstancy
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerBallBounds.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.StartFromEtaleDistance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ClosedColors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.ChartModelExistenceAndBaseMoves
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BaseDistance.dist_eq_of_same_point (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.ChartDistanceIndependentOfChart p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.chartDistEtale_of_ballTransport <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDistance.exists_point_transfer_of_dist_lt_one
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDistance.exists_point_transfer_of_dist_lt_one _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDistance.exists_point_transfer_of_dist_lt_one q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDistance.exists_point_transfer_of_dist_lt_one q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ExistsChartModelRing p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.existsChartModelRing_of <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.dictionary_of_model_tie
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.dictionary_of_model_tie _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.dictionary_of_model_tie q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.dictionary_of_model_tie q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_integral_model_of_chart_ring
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_integral_model_of_chart_ring _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_integral_model_of_chart_ring q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_integral_model_of_chart_ring q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.model_hypothesis_of_ring_tie
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.model_hypothesis_of_ring_tie _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.model_hypothesis_of_ring_tie q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.model_hypothesis_of_ring_tie q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.blowup_points_of_model_tie
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.blowup_points_of_model_tie _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.blowup_points_of_model_tie q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.blowup_points_of_model_tie q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tilt_points_of_model_tie
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tilt_points_of_model_tie _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tilt_points_of_model_tie q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.tilt_points_of_model_tie q
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_model_ring_tied_to_chart
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_model_ring_tied_to_chart _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_model_ring_tied_to_chart q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_model_ring_tied_to_chart q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsChartModel p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_models_of_comparison_ring <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.exists_chart_model_ring q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BaseOverItself p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tower_start_over_base_of_distance_etale <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BaseDistance.dist_eq_of_same_point
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BaseDistance.dist_eq_of_same_point _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BaseDistance.dist_eq_of_same_point q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BaseDistance.dist_eq_of_same_point q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.specializes_iff_of_tube_relation (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesPreserveSpecializationPointwise p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tubesPreserveSpecializationPointwise_of_chartModel <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.exists_chart_model q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself_move_closed (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BaseOverItselfMoveClosed p := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.baseOverItselfMoveClosed_of_baseOverItself <;>
    first
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself
    | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself _
    | exact fun q _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself q
    | exact fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.base_over_itself q

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.ChartModelExistenceAndBaseMoves
