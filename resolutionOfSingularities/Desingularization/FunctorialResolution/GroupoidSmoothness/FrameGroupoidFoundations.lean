import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrameGroupoidConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.GenericSmoothnessOfSubgroupoids
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrobeniusTwistedEtaleCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.AdicLiftOfPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleCoordinates
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

theorem frame_groupoid_foundations : Rees.FrameGroupoidFoundations.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact generic_smoothness_of_subgroupoids
  · exact closure_criterion
  · exact frobenius_twisted_etale_charts
  · exact adic_lift_of_points
  · exact exists_etale_coordinates

end Desingularization.FunctorialResolution.GroupoidSmoothness
