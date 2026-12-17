import Desingularization.FunctorialResolution.GoodSetups.BaseChangeOfCharts
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.LocalPackages
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.JetGroupoidExistence.QuotientSections
import Desingularization.FunctorialResolution.JetGroupoidPresentation
import Desingularization.FunctorialResolution.SetupOverBase.QuotientSmoothness
import Desingularization.FunctorialResolution.SmoothLocus.FrobeniusImage
import Desingularization.FunctorialResolution.SmoothLocus.SmoothNeighborhood
namespace Desingularization.FunctorialResolution.GoodSetups.ExistenceOverGoodBases
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.local_setup_package_exists (hBB : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasicProperties.{u}) (hSE3 : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsExistAfterBaseChange.{u}) (hSE3L : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsLocalize.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.LocalSetupPackageExists.{u} :=
  _root_.Desingularization.FunctorialResolution.GoodSetups.local_setup_package_exists_of_jet_package
    (_root_.Desingularization.FunctorialResolution.GoodSetups.jet_package_after_localization_of_facts hBB hSE3L _root_.Desingularization.FunctorialResolution.GoodSetups.tube_exists_of_chart_bounds _root_.Desingularization.FunctorialResolution.GoodSetups.piece_dimension_le_jet_rank_add _root_.Desingularization.FunctorialResolution.SmoothLocus.frobeniusImageLocalizes
      _root_.Desingularization.FunctorialResolution.GoodSetups.base_change_charts_good _root_.Desingularization.FunctorialResolution.GoodSetups.relative_dimension_adds_under_smooth_base_change)
    hSE3 _root_.Desingularization.FunctorialResolution.exists_jet_groupoid_presentation _root_.Desingularization.FunctorialResolution.GoodSetups.chart_constant_bounds_exist _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_presentation_degree_bound _root_.Desingularization.FunctorialResolution.JetGroupoidExistence.section_reduces_to_quotient
    _root_.Desingularization.FunctorialResolution.SetupOverBase.frobeniusImageSmooth

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.good_setup_exists_over_good_base_of_facts (hLoc : _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialFractionsCompatible.{u}) (hBB : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasicProperties.{u}) (hSE3 : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsExistAfterBaseChange.{u})
    (hSE3L : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsLocalize.{u}) (hNb : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothNeighborhoodWithSection.{u}) (hDF : _root_.Desingularization.FunctorialResolution.GoodSetups.DomainHasSinglePiece.{u}) (hSE2 : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataExists.{u})
    (hBC : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataBaseChange.{u}) (hSp : _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataSplitsByWeight.{u}) (hG : _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothBaseChangeRealizedGeometrically.{u}) (hP : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodBasePullsBack.{u}) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetupExistsOverGoodBase.{u} :=
  _root_.Desingularization.FunctorialResolution.GoodSetups.good_setup_exists_over_good_base_of_ring_stage
    (_root_.Desingularization.FunctorialResolution.GoodSetups.smooth_neighborhood_with_package_of_facts hLoc (_root_.Desingularization.FunctorialResolution.GoodSetups.local_setup_package_exists hBB hSE3 hSE3L) hNb hSE2 hBC hSp hDF
      _root_.Desingularization.FunctorialResolution.GoodSetups.relative_dimension_adds_under_smooth_base_change _root_.Desingularization.FunctorialResolution.GoodSetups.piece_charts_smooth_of_relative_dimension)
    hG hP

end

end Desingularization.FunctorialResolution.GoodSetups.ExistenceOverGoodBases
