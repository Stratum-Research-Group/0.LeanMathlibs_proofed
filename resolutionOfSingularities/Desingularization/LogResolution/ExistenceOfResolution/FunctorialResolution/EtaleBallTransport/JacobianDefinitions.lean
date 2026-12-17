import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
open AlgebraicGeometry CategoryTheory

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian {p : ℕ} {n n' : ℕ} {S S' : Type u} [CommRing S] [CommRing S'] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'}
    (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') : Matrix (Fin n) (Fin n') S' :=
  Matrix.of fun i l => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.partialDeriv C' l (L.Φ (C.coord i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.IsEtaleOverDatum {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
    (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L' : Fin s → Finset (Fin χ'.n)) (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C)
    (φq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ'.S ⧸ Ideal.span {χ'.C.equation p}))
    (φb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* (χ'.S ⧸ Ideal.span {((p : ℕ) : χ'.S)})) : Prop :=
  φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
  φb.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ ∧
  χ'.c ≫ 𝟙 X.V = Spec.map (CommRingCat.ofHom φq) ≫ χ.c ∧
  Smooth (Spec.map (CommRingCat.ofHom φb)) ∧
  ∀ m, (Spec.map (CommRingCat.ofHom φb)).base ⁻¹' (⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l) = ⋃ l ∈ L' m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ'.C l

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.ChartDimensionsEqual (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
  (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X L' γ' →
  ∀ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) φq φb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.IsEtaleOverDatum X χ L χ' L' Φ φq φb → χ.n = χ'.n

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianUnitModEquation (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
  (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X L' γ' →
  ∀ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) φq φb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.IsEtaleOverDatum X χ L χ' L' Φ φq φb → ∀ hn : χ.n = χ'.n,
    IsUnit (Ideal.Quotient.mk (Ideal.span {χ'.C.equation p})
      (Matrix.det (Matrix.of fun i k : Fin χ.n => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.logJacobian Φ i (Fin.cast hn k))))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.LogMultiplicitiesSumOne (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
  ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ), χ.IsStrictWithColours X L γ →
  ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L' : Fin s → Finset (Fin χ'.n)) (γ' : Fin χ'.n → ℕ), χ'.IsStrictWithColours X L' γ' →
  ∀ (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ'.C) φq φb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.IsEtaleOverDatum X χ L χ' L' Φ φq φb →
  ∀ j' : χ'.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' →
  ∀ l ∈ χ'.C.xs, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ'.C.equation p)) (j' (χ'.C.coord l)) < 1 → ∑ i ∈ χ.C.xs, Φ.a i l = 1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleBallTransport.JacobianDefinitions
