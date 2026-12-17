import Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.WindowMaps
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegralClosureDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartDataSupplement
section

open NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.ExistsBallParametrization (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : Prop :=
  ∀ (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (jB : SB →+* WittVector p O) (τB : Fin nB → O) (ρ : O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp CB jB τB → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jB (CB.equation p)) →
    ∃ (ιB : SB →+* MvPowerSeries (Fin (nB + l)) (WittVector p O)) (h : MvPowerSeries (Fin (nB + l)) (WittVector p O)),
      ιB (CB.equation p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τB i ^ CB.α i) h ∧ (∀ s, MvPowerSeries.constantCoeff (ιB s) = jB s) ∧
      ∀ i, ιB (CB.coord i) = MvPowerSeries.C (jB (CB.coord i)) +
        MvPowerSeries.C (jB (CB.logCoordOrOne i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.SimilarLiftIsBallPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB l : ℕ) (SB : Type u) [CommRing SB] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → ∀ (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) (jB₁ jB₂ : SB →+* WittVector p O) (τB₁ τB₂ : Fin nB → O)
    (g₁ g₂ : Fin l → WittVector p O) (ρ : O) (ιB : SB →+* MvPowerSeries (Fin (nB + l)) (WittVector p O)),
    1 ≤ N → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp CB jB₁ τB₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp CB jB₂ τB₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jB₁ (CB.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jB₂ (CB.equation p)) →
    Vp.v ρ = Vp.v (∏ i, τB₁ i ^ CB.α i) ^ N →
    (∀ s, MvPowerSeries.constantCoeff (ιB s) = jB₁ s) →
    (∀ i, ιB (CB.coord i) = MvPowerSeries.C (jB₁ (CB.coord i)) +
        MvPowerSeries.C (jB₁ (CB.logCoordOrOne i) * WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i)) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear Vp CB N jB₁ jB₂ g₁ g₂ (Vp.v (∏ i, τB₁ i ^ CB.α i)) →
    ∃ (ε : Fin (nB + l) → O) (ψ : MvPowerSeries (Fin (nB + l)) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε ≤ Vp.v (∏ i, τB₁ i ^ CB.α i) ∧
      (∀ s, jB₂ s - ψ (ιB s) ∈ Ideal.span {jB₂ (CB.equation p)}) ∧
      ∀ a, g₂ a - ψ (MvPowerSeries.C (g₁ a) * (1 + MvPowerSeries.X (Fin.natAdd nB a))) ∈ Ideal.span {jB₂ (CB.equation p)}
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallChartDataSupplement
