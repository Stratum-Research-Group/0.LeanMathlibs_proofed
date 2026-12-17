import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.IsNonarchimedeanNorm.NonarchimedeanNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.UntiltRingLocality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.Criterion
open AlgebraicGeometry CategoryTheory Topology
open scoped NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.isUnit_iff_valuation_eq_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (a : O) :
    IsUnit a ↔ Vp.v a = 1 :=
  ⟨fun h => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_valuation Vp).map_eq_one_of_isUnit h, fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_valuation_eq_one Vp h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.isUnit_iff_untiltRingNorm_eq_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) : IsUnit x ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x = 1 :=
  ⟨fun h => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isNonarchimedeanNorm_untiltNorm Vp hξ).map_eq_one_of_isUnit h, fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isUnit_of_untiltNorm_eq_one Vp hξ h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.tube_normal_crossings_of_coordinates_form (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularParameters.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularCoordinates.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb hC O _ _ _ Vp hAC hF1 w y hwy
  obtain ⟨hreg, m, z, r, κ, b, hspan, hdim, hκ, hZ, hcol, hnorm⟩ :=
    hN s T Θ X J K W ν χ L γ tb Jb hC O Vp hAC hF1 w y hwy
  refine ⟨hreg, m, z, r, κ, b, hspan, hdim, hκ, hZ, hcol, ?_⟩
  intro i w' h y' h' hw'y'
  obtain ⟨jj, τb, hCh, hCorr, ⟨P', hP'ν, hP'c⟩, ⟨ρ', hρ', hρ'c⟩⟩ := hw'y'
  have hOyL : IsLocalRing (WittVector p O ⧸ Ideal.span {jj (χ.C.equation p)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLocalRing_untiltRing Vp hCh.2
  have hOL : IsLocalRing O := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalityByNorms.isLocalRing_of_perfectValuation Vp
  have hP'w' : P'.base (IsLocalRing.closedPoint _) = w' :=
    hP'c _ (IsLocalRing.isClosed_singleton_closedPoint _)
  have hρ'y' : ρ'.base (IsLocalRing.closedPoint O) = y' :=
    hρ'c _ (IsLocalRing.isClosed_singleton_closedPoint _)
  subst hP'w' hρ'y'
  have hn := hnorm i jj τb hCh hCorr hOyL hOL P' ρ' hP'ν hρ' h h'
  rw [← isUnit_map_iff (Scheme.stalkClosedPointTo P').hom,
    ← isUnit_map_iff (Scheme.stalkClosedPointTo ρ').hom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.isUnit_iff_untiltRingNorm_eq_one Vp hCh.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.isUnit_iff_valuation_eq_one Vp, hn]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.tube_normal_crossings_of_comparison_ring_of_transfer (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ExistsChartModelRing.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TransferAlongChartModels.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularCoordinates.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.tube_normal_crossings_of_coordinates_form (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.tubesTransferRegularParameters_of hM hT)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeNormalCrossings.Criterion
