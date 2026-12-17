import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.FinitePresentation
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
section

open NNReal

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section

variable {n : ℕ} {S : Type w} [CommRing S]

end

variable {n : ℕ} {S : Type w} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationAtLiftIsDistinguished (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j (C.equation p))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsUniquePowerSeriesExtension (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O), (∃ J, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) ∧
    ∀ J J', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J' → J = J'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.EquationEqDistinguishedPowerSeries (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J → ∃ h, J (C.equation p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ₀ i ^ C.α i) h

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointIsLiftAndChartDistEqRadius (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (ψ.toRingHom.comp J) τ₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j (ψ.toRingHom.comp J) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPointOfChartDistLtOne (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1 →
    ∃ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ ∧
      Ideal.span {ψ (J (C.equation p))} = Ideal.span {j' (C.equation p)} ∧
      ∀ s, j' s - ψ (J s) ∈ Ideal.span {j' (C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartEquationNormLeDist (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' : Fin n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1 →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.equation p)) (j (C.equation p)) ≤ V.v (∏ i, τ₀ i ^ C.α i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistIndepOfLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j₂ j' j'₂ : S →+* WittVector p O) (τ₀ τ₂ τ₀' τ₂' : Fin n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j₂ τ₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j'₂ τ₂' →
    (∀ s, j₂ s - j s ∈ Ideal.span {j (C.equation p)}) →
    (∀ s, j'₂ s - j' s ∈ Ideal.span {j' (C.equation p)}) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j₂ j'₂ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j'

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistUltrametric (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' j'' : S →+* WittVector p O) (τ₀ τ₀' τ₀'' : Fin n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j'' τ₀'' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j'' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' < 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j'' < 1 →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j' j = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j' j'' ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j'')

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartSupplement
