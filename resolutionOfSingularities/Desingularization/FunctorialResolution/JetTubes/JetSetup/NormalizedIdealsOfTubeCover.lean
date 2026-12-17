import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartIdealsFromDescent
import Desingularization.FunctorialResolution.JetTubes.JetSetup.DescentPackageExistence
import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartMapUniqueness
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorPointCover
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TensorCoordinates
import Desingularization.FunctorialResolution.JetTubes.JetSetup.JacobianData
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] JetSetup.normalizedChartAlgebra

theorem normalizedIdealsExist_of_tubeCover (T6 : S.TubeCover) (hL63b : S.NearbyFormalPointsTransport) : S.NormalizedIdealsExist := by
  apply S.jet_property_of_descent_packages
  intro h hh φ hC hX 𝔞 𝔟 hpow hfib b hb
  have hcm := S.chart_map_unique_extension h hh φ hC hX
  let _ : Algebra (S.DilatationPolynomialRing h) (S.AwayShiftedCoord h) := φ.toAlgebra
  have _ : Algebra.Smooth (S.DilatationPolynomialRing h) (S.AwayShiftedCoord h) := hcm.1
  let _ : CommRing ↥(S.normalizedChart h 𝔞 b) :=
    @Subalgebra.toCommRing _ _ AddMonoidAlgebra.commRing _ _ (S.normalizedChart h 𝔞 b)
  have hcov := S.tensor_points_cover h φ hC 𝔞 𝔟 hfib b hb
  have hJ := S.tube_cover_jacobian_data T6 h _
    (S.tensor_parameter_compatible h φ hC 𝔞 b)
    (S.tensor_scalars_compatible h φ hC hX 𝔞 b)
    (S.tensor_constants_compatible h φ hC hX 𝔞 b)
    (S.tensor_coordinates_compatible h φ hC hX 𝔞 b)
    (S.tensor_ideal_compatible h φ hC hX 𝔞 b 𝔟 hfib hb)
    hL63b
  exact S.exists_descent_package h φ 𝔞 b hcm.2 (S.tubeChartUnit h) hcov _ _ _ hJ

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
