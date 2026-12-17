import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallTransport.StrictChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartExistence.EtaleDeformationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.NaturalChartTranslation.NaturalChartTranslation
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ) :
    D.baseChart.S →+* FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) :=
  (algebraMap (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}) _).comp ((Ideal.Quotient.mk (Ideal.span {D.chart.C.equation p})).comp D.baseLift.L.Φ)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j₁ : D.chart.S →+* WittVector p O) (τ₁ : Fin D.chart.n → O) where
  baseCoordinates : Fin D.baseChart.n → O
  scale : O
  powerSeriesMap : D.baseChart.S →+* MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O)
  equationRemainder : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O)
  denominator : D.baseChart.S
  denominatorValue : O
  numGenerators : ℕ
  generators : Fin numGenerators → D.chart.S
  numerators : Fin numGenerators → D.baseChart.S
  coordinateNumerator : Fin D.chart.n → D.baseChart.S
  isLift_baseCoordinates : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp D.baseChart.C (j₁.comp D.baseLift.L.Φ) baseCoordinates
  valuation_baseMonomial : Vp.v (∏ i, baseCoordinates i ^ D.baseChart.C.α i) = Vp.v (∏ i, τ₁ i ^ D.chart.C.α i)
  valuation_scale : Vp.v scale = Vp.v (∏ i, τ₁ i ^ D.chart.C.α i) ^ Bs.N
  powerSeriesMap_equation : powerSeriesMap (D.baseChart.C.equation p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, baseCoordinates i ^ D.baseChart.C.α i) equationRemainder
  constantCoeff_powerSeriesMap : ∀ x, MvPowerSeries.constantCoeff (powerSeriesMap x) = j₁ (D.baseLift.L.Φ x)
  powerSeriesMap_coordinate : ∀ i, powerSeriesMap (D.baseChart.C.coord i) = MvPowerSeries.C (j₁ (D.baseLift.L.Φ (D.baseChart.C.coord i))) +
    MvPowerSeries.C (j₁ (D.baseLift.L.Φ (D.baseChart.C.logCoordOrOne i)) * WittVector.teichmuller p scale) * MvPowerSeries.X (Fin.castAdd 0 i)
  powerSeriesMap_mem_span_of_mem : ∀ x, D.baseLift.L.Φ x ∈ Ideal.span {D.chart.C.equation p} → powerSeriesMap x ∈ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, baseCoordinates i ^ D.baseChart.C.α i) equationRemainder}
  integrallyClosed : ∀ x : FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}),
    (∃ P : Polynomial D.baseChart.S, P.Monic ∧ P.eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D) x = 0) → ∃ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D y = x
  fraction_spec : ∀ x : FractionRing (D.chart.S ⧸ Ideal.span {D.chart.C.equation p}), ∃ a b : D.baseChart.S,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D b ≠ 0 ∧ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.baseToFractionRing D a
  denominator_not_mem : D.baseLift.L.Φ denominator ∉ Ideal.span {D.chart.C.equation p}
  denominatorValue_ne_zero : denominatorValue ≠ 0
  untiltNorm_denominator : ∀ (ε : Fin (D.baseChart.n + 0) → O)
    (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, baseCoordinates i ^ D.baseChart.C.α i) equationRemainder)) (ψ (powerSeriesMap denominator)) = Vp.v denominatorValue
  generators_spec : ∀ x : D.chart.S, ∃ P : MvPolynomial (Fin numGenerators) D.baseChart.S,
    x - MvPolynomial.eval₂ D.baseLift.L.Φ generators P ∈ Ideal.span {D.chart.C.equation p}
  numerators_spec : ∀ i, generators i * D.baseLift.L.Φ denominator - D.baseLift.L.Φ (numerators i) ∈ Ideal.span {D.chart.C.equation p}
  untiltNorm_numerator_le : ∀ i (ε : Fin (D.baseChart.n + 0) → O)
    (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, baseCoordinates i ^ D.baseChart.C.α i) equationRemainder)) (ψ (powerSeriesMap (numerators i))) ≤ Vp.v denominatorValue
  coordinateNumerator_spec : ∀ i ∈ D.chart.C.xs, D.chart.C.coord i * D.baseLift.L.Φ denominator - D.baseLift.L.Φ (coordinateNumerator i) ∈ Ideal.span {D.chart.C.equation p} ∧
    ∀ (ε : Fin (D.baseChart.n + 0) → O)
      (ψ : MvPowerSeries (Fin (D.baseChart.n + 0)) (WittVector p O) →ₐ[WittVector p O] WittVector p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, baseCoordinates i ^ D.baseChart.C.α i) equationRemainder)) (ψ (powerSeriesMap (coordinateNumerator i))) = Vp.v (τ₁ i) * Vp.v denominatorValue

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
