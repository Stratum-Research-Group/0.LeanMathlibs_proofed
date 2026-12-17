import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelPackages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialChartConclusion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.OpenTowerModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointsInBalls
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizingUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TubePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.NormalizedBlowupOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.RadicalSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.WittLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.ExistsStrictChart
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOverIntLocalizations.EquivarianceAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelExistence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.equivariant_of_stable_of_steps (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsLocalModelPackage.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerEquivariantOnModel.{u} p)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerStableUnderIdeal.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.PointTransferToCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariantOfMoveStable.{u} p := by
  intro sB Bs s X ρ hO hCl hEq K hK W ν hN hW O _ _ _ Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hM
  have hnt : Nontrivial (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.not_isUnit_of_isDistinguished Vp hj.2 (Ideal.span_singleton_eq_top.mp h))
  obtain ⟨z⟩ : Nonempty (PrimeSpectrum (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) := inferInstance
  obtain ⟨UB, i1, i2, i3, Kf, i4, i5, i6, MB, MV, MW, B, hx, hPk, W₁, hMod, hOp, hInv, hQ, hOp2, hNe, hInv2, hGood⟩ :=
    hC sB Bs s X ρ hO hCl K hK W ν hN hW ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z)
  let _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.intLocalizationToWitt p O).toAlgebra
  have hEU := hE sB Bs s X ρ hO hCl UB Kf MB MV B hPk.1 O Vp hAC hSF hEq
  have hSU := hS sB Bs s X ρ hO hCl K W ν hN UB Kf MB MV MW B hPk O Vp hAC hSF hK
  have hpB : B.F.p = p := hPk.1.2.2.2.2.2
  have hNB : B.N = Bs.N := hPk.1.2.2.2.2.1
  have hBase : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase B.F (some Bs.N) := ⟨Bs.one_le_N, B.snc⟩
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOverIntLocalizations.equivariantOfStableIdealOverEquivariant_intLocalizationAtPrime p ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl p _⟩ Kf Kf p O Vp hAC
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) B.F (some Bs.N) 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B) hpB hBase W₁ MV.pointSpace MW.pointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.modelIdeal MV K)
    hMod hOp hInv hEU hQ hOp2 hNe hInv2 hGood hSU
  obtain ⟨P, Q, hPt, hMv, hback⟩ :=
    hP sB Bs s X ρ hO hCl K W ν hN hK.1.2.1 hW UB Kf MB MV MW B hPk O Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hM ⟨z, hx⟩
  exact hback (hU.2 P hPt Q hMv)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsLocalModelPackage.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_local_model_package_of_snc_of_good p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.snc_of_good_principal_boundary (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.normalizedBlowupOpen p)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.monomials_factor_through_chart_coordinates (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MonomialsFactorThroughChartCoordinates.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.monomials_factor_of_mem_and_params p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_monomial_mem_pulled_ideal p) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.chart_coordinates_unit_or_prime

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.move_preserves_monomial_values (p : ℕ) [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MoveGivesChartMoveSameChart.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovePreservesMonomialValues.{u} p := by
  first
  | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.move_preserves_monomial_values_of_charts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_strict_chart_at_center (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartCovers.exists_strict_chart p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.monomials_factor_through_chart_coordinates p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_chart_lift_of_centered_point p) hM
  | exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.move_preserves_monomial_values_of_charts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_strict_chart_at_center (T2AdaptExEA.strictChart p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.monomials_factor_through_chart_coordinates p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_chart_lift_of_centered_point p) hM

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_equivariant_on_model_of_center_and_move (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MovedPointsShareCenter.{u} p) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MoveGivesChartMoveSameChart.{u} p)
    (hMP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariantUnderCentreMoves (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.TowerEquivariantOnModel.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.tower_equivariant_on_model_of_open_model (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.model_points_are_good_of_snc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.snc_of_good_principal_boundary (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_open_tower_model_of_open_normalized_blowup p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalModelCompatibility.normalizedBlowupOpen p)) hMP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.move_preserves_monomial_values p hM)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.point_transfer_to_charts (p : ℕ) [Fact p.Prime] (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.CoordinateLocallyUnitMultiple.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.PointTransferToCharts.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.point_transfer_to_charts_of_ball p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_realizing_untilt_point p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_points_in_ball p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.equal_monomial_values_give_chart_conclusion_of_unit p hX)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.move_gives_chart_move_same_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.MoveGivesChartMoveSameChart.{u} p := by
  intro sB Bs s X ρ hO hCl UB _ _ Kf _ _ _ MB MV B hPk O _ _ _ Vp _ hAC hSF χ L γ hχ j j' hj hj' P Q hr hr' _ hM
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.moves_of_realized_points_are_chart_moves p sB Bs s X ρ hO hCl UB Kf MB MV B hPk O Vp hAC hSF χ L γ hχ χ L γ hχ j j' hj hj' P Q hr hr' hM

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.LocalModelExistence
