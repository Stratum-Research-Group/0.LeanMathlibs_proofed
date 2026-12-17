import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.DenominatorRelations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.ChartLocalizationCondition
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.NormalizedBlowupChartLocalization (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ (q : Ideal (D.chart.S ⧸ Ideal.span {D.chart.C.equation p})) [q.IsPrime],
  ∃ (N : Type u) (_ : CommRing N) (ψ : D.baseChart.S →+* N) (φ : N →+* Localization.AtPrime q) (c : D.baseChart.S),
    (∀ x, φ (ψ x) = algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) (D.baseLift.L.Φ x))) ∧
    (∀ n : N, ∃ (k : ℕ) (h : D.baseChart.S), n * ψ c ^ k = ψ h) ∧
    (∃ (k : ℕ) (y : N), ψ (∏ i, D.baseChart.C.coord i ^ D.baseChart.C.α i) ^ k = ψ c * y) ∧
    ∀ x : D.chart.S, ∃ n₁ n₂ : N, IsUnit (φ n₂) ∧
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p}) x) * φ n₂ = φ n₁

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointIdeals.ChartLocalizationCondition
