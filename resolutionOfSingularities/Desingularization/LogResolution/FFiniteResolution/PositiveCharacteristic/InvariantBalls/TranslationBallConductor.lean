import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PowerConductor
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogRegularLocalRing
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

lemma LocalRingAtCenter.radicalIn_boundaryIdeal {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) :
    radicalIn C.R (LocalRingAtCenter.boundaryIdeal C C.R) = radicalIn C.R {∏ i, C.x i} := by
  unfold LocalRingAtCenter.boundaryIdeal radicalIn spanIn
  rw [Submodule.span_eq]

theorem LocalRingAtCenter.exists_isTranslationBall_and_isInPowerConductor (hA : PowerSeriesMapProperties k) (hB : SubalgebraSpecProperties k) (hT : LogCharts.TaylorMapExistsUniqueAtPoint k) (hS : LogCharts.LogCoordIsPBasis k) (hGC : LogCharts.LogChartOnBasicOpen k) :
    ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η),
    (∃ q : PowerSeriesHom k K C.CoordinateIndex, IsTranslationBall k q C.coord C.isLogCoord ∧ C.PreservesRingAndMonomials q) ∧
    (∀ l, ∃ α : PowerSeriesHom k K Unit, C.IsCoordinateTranslation l α ∧ C.PreservesRingAndMonomials α) ∧
    ∃ A h, A.FG ∧ C.R ∈ spec A ∧ IsInPowerConductor C.coord A h ∧ IsUnitIn C.R h := by
  intro K _ _ η C
  obtain ⟨L, hr, hc, hd, hQ, he, hy, hW⟩ :=
    RegularChartLogCoord.exists_logCoordinates_of_radicalIn_eq (k := k) C (LocalRingAtCenter.boundaryIdeal C C.R) (LocalRingAtCenter.radicalIn_boundaryIdeal k C)
  obtain ⟨q, hq, hk⟩ := LocalRingAtCenter.exists_isTranslationBall_of_logCoordinates hT hS C L hr hc hd he hy hW
  refine ⟨⟨q, hq, hk⟩, fun l => LocalRingAtCenter.exists_isCoordinateTranslation_of_isTranslationBall hA C q hq hk l, ?_⟩
  exact LocalRingAtCenter.exists_isInPowerConductor_of_logCoordinates hB hGC C L hQ hr hc hd he hy hW

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
