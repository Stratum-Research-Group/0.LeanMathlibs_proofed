import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.WindowConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MoveConditions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointMovesWithCentre (p : ℕ) [Fact p.Prime] : Prop :=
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
  ∀ (ε : Fin (D.baseChart.n + 0) → O)
    (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
  ∃ jQ : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart jQ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ D.chart j₁ D.chart jQ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ jQ ∧
    Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)} = Ideal.span {jQ (D.chart.C.equation p)} ∧
    ∀ x, jQ (D.baseLift.L.Φ x) - ψ (ιB x) ∈ Ideal.span {jQ (D.chart.C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointMoves (p : ℕ) [Fact p.Prime] : Prop :=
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
  ∀ (ε : Fin (D.baseChart.n + 0) → O)
    (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
  ∃ jQ : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart jQ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ D.chart j₁ D.chart jQ ∧
    Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)} = Ideal.span {jQ (D.chart.C.equation p)} ∧
    ∀ x, jQ (D.baseLift.L.Φ x) - ψ (ιB x) ∈ Ideal.span {jQ (D.chart.C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.BallPointKeepsCentre (p : ℕ) [Fact p.Prime] : Prop :=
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
  ∀ (ε : Fin (D.baseChart.n + 0) → O)
    (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
  ∀ jQ : D.chart.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp D.chart jQ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ D.chart j₁ D.chart jQ →
    Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ D.baseChart.C.α i) h)} = Ideal.span {jQ (D.chart.C.equation p)} →
    (∀ x, jQ (D.baseLift.L.Φ x) - ψ (ιB x) ∈ Ideal.span {jQ (D.chart.C.equation p)}) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j₁ jQ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPointMoves.MoveConditions
