import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MoveConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.DenominatorConditions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.CommonDenominatorForGenerators (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V) → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (j₁ : D.chart.S →+* WittVector p O) (τ₁ : Fin D.chart.n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.chart.C j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (D.chart.C.equation p)) →
  ∀ (r : ℕ) (gen : Fin r → D.chart.S),
  ∃ (s0 : D.baseChart.S) (num : Fin r → D.baseChart.S) (numx : Fin D.chart.n → D.baseChart.S) (β : Fin D.chart.n → ℕ) (w d : D.chart.S),
    (∀ i, gen i * D.baseLift.L.Φ s0 - D.baseLift.L.Φ (num i) ∈ Ideal.span {D.chart.C.equation p}) ∧
    (∀ i ∈ D.chart.C.xs, D.chart.C.coord i * D.baseLift.L.Φ s0 - D.baseLift.L.Φ (numx i) ∈ Ideal.span {D.chart.C.equation p}) ∧
    d * D.baseLift.L.Φ s0 - (∏ l, D.chart.C.coord l ^ β l) * w ∈ Ideal.span {D.chart.C.equation p} ∧
    (∀ l ∉ D.chart.C.xs, β l = 0) ∧ Vp.v ((j₁ w).coeff 0) = 1 ∧ Vp.v ((j₁ d).coeff 0) = 1

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.CommonDenominatorForElement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V) → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (j₁ : D.chart.S →+* WittVector p O) (τ₁ : Fin D.chart.n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.chart.C j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (D.chart.C.equation p)) →
  ∀ g : D.chart.S, ∃ (e h : D.baseChart.S) (β : Fin D.chart.n → ℕ) (w d : D.chart.S),
    g * D.baseLift.L.Φ e - D.baseLift.L.Φ h ∈ Ideal.span {D.chart.C.equation p} ∧
    d * D.baseLift.L.Φ e - (∏ l, D.chart.C.coord l ^ β l) * w ∈ Ideal.span {D.chart.C.equation p} ∧
    (∀ l ∉ D.chart.C.xs, β l = 0) ∧ Vp.v ((j₁ w).coeff 0) = 1 ∧ Vp.v ((j₁ d).coeff 0) = 1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.DenominatorConditions
