import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
section

open NNReal

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductions (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O) (ϖ : O) : Prop :=
  (∀ s, WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s) ∈ Ideal.span {ϖ}) ∧
  ∀ i ∈ C.xs, WittVector.constantCoeff (j' (C.coord i)) - WittVector.constantCoeff (j (C.coord i)) ∈
    Ideal.span {ϖ * WittVector.constantCoeff (j (C.coord i))}

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O) (τ₀ τ₀' ξ : Fin n → O) (ϖ : O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j' τ₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ₀ ξ →
    V.v (∏ i, τ₀ i ^ C.α i) ≤ V.v ϖ → V.v ϖ < 1 →
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j j' ≤ V.v ϖ) ↔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsAdmissible V C τ₀' ξ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HasEqualReductions C j j' ϖ))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (j : SB →+* WittVector p O) (τ β : Fin nB → O),
    1 ≤ N → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ → (∀ i, V.v (β i) ≤ 1) →
    ∃ j', _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j' τ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (CB.equation p)) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j j' = V.v (∏ i, τ i ^ CB.α i) ^ N * Finset.univ.sup (fun i => V.v (β i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) {l : ℕ} (j j₁ j₂ j₃ : SB →+* WittVector p O) (τ β β' : Fin nB → O)
    (g : Fin l → WittVector p O),
    1 ≤ N → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ → (∀ i, V.v (β i) ≤ 1) → (∀ i, V.v (β' i) ≤ 1) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j₁ β' j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j (β + β') j₃ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₁ (CB.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₂ (CB.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₃ (CB.equation p)) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N j₂ j₃ g g (V.v (∏ i, τ i ^ CB.α i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLiftOfBall (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (j jQ : SB →+* WittVector p O) (τ τQ : Fin nB → O),
    1 ≤ N → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB jQ τQ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j jQ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V CB j jQ < V.v (∏ i, τ i ^ CB.α i) ^ N →
    ∃ β : Fin nB → O, (∀ i, V.v (β i) < 1) ∧ ∃ j', _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j β j' ∧
      ∀ s, j' s - jQ s ∈ Ideal.span {jQ (CB.equation p)}
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
