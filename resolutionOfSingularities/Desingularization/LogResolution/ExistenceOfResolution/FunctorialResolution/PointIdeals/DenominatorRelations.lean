import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.DenominatorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.DenominatorRelations
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.BlowupChartDenominatorRelations (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ (Q : Ideal D.chart.S), Q.IsPrime → D.chart.C.equation p ∈ Q → ∀ g : D.chart.S,
  ∃ (c e h : D.baseChart.S) (m k : ℕ) (w d d' y : D.chart.S), w ∉ Q ∧ d ∉ Q ∧ d' ∉ Q ∧
    g * D.baseLift.L.Φ e - D.baseLift.L.Φ h ∈ Ideal.span {D.chart.C.equation p} ∧
    d * D.baseLift.L.Φ e - D.baseLift.L.Φ c ^ m * w ∈ Ideal.span {D.chart.C.equation p} ∧
    d' * D.baseLift.L.Φ (∏ i, D.baseChart.C.coord i ^ D.baseChart.C.α i) ^ k - D.baseLift.L.Φ c * y ∈ Ideal.span {D.chart.C.equation p}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.DenominatorRelations
