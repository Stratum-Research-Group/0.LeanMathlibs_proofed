import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.IsomorphismConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowConditions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionMapInjective (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ x : D.baseChart.S, D.baseLift.L.Φ x ∈ Ideal.span {D.chart.C.equation p} → x ∈ Ideal.span {D.baseChart.C.equation p}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionIntegrallyClosed (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ x : FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}),
    (∃ P : Polynomial D.baseChart.S, P.Monic ∧ P.eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D) x = 0) → ∃ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D y = x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ReductionFractionsFromBase (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ x : FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}), ∃ a b : D.baseChart.S,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D b ≠ 0 ∧ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D a

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowDenominators (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (sB : ℕ) (Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB) (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (ρ : X.V ⟶ Bs.X.V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveClosed Bs X ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V) → ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ,
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (j₁ : D.chart.S →+* WittVector p O) (τ₁ : Fin D.chart.n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.chart.C j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j₁ (D.chart.C.equation p)) →
  ∀ (τB : Fin D.baseChart.n → O) (ρ₀ : O) (ιB : D.baseChart.S →+* MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O))
    (h : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.baseChart.C (j₁.comp D.baseLift.L.Φ) τB →
    Vp.v (∏ i, τB i ^ D.baseChart.C.α i) = Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) →
    Vp.v ρ₀ = Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) ^ Bs.N →
    ιB (D.baseChart.C.equation p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h →
    (∀ x, MvPowerSeries.constantCoeff (ιB x) = j₁ (D.baseLift.L.Φ x)) →
    (∀ i, ιB (D.baseChart.C.coord i) = MvPowerSeries.C (j₁ (D.baseLift.L.Φ (D.baseChart.C.coord i))) +
      MvPowerSeries.C (j₁ (D.baseLift.L.Φ (D.baseChart.C.logCoordOrOne i)) * WittVector.teichmuller p ρ₀) * MvPowerSeries.X (Fin.castAdd 0 i)) →
  ∀ (r : ℕ) (gen : Fin r → D.chart.S),
  ∃ (s0 : D.baseChart.S) (a0 : O) (num : Fin r → D.baseChart.S) (numx : Fin D.chart.n → D.baseChart.S),
    D.baseLift.L.Φ s0 ∉ Ideal.span {D.chart.C.equation p} ∧ a0 ≠ 0 ∧
    (∀ (ε : Fin (D.baseChart.n + 0) → O)
      (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)) (ψ (ιB s0)) = Vp.v a0) ∧
    (∀ i, gen i * D.baseLift.L.Φ s0 - D.baseLift.L.Φ (num i) ∈ Ideal.span {D.chart.C.equation p}) ∧
    (∀ i (ε : Fin (D.baseChart.n + 0) → O)
      (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)) (ψ (ιB (num i))) ≤ Vp.v a0) ∧
    (∀ i ∈ D.chart.C.xs, D.chart.C.coord i * D.baseLift.L.Φ s0 - D.baseLift.L.Φ (numx i) ∈ Ideal.span {D.chart.C.equation p} ∧
      ∀ (ε : Fin (D.baseChart.n + 0) → O)
        (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)) (ψ (ιB (numx i))) = Vp.v (τ₁ i) * Vp.v a0)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowConditions
