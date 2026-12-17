import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBallSupplement
section

open NNReal

universe u v' w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsPowerSeriesLiftOfQuotientMap (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n n' : ℕ) (S' : Type w) [CommRing S'] : Prop :=
  ∀ (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S') (j' : S' →+* WittVector p O) (τ' : Fin n' → O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O))
    (π₀ : O) (ρ : Fin n → O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (σ : S' →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)})),
    V.v π₀ < 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' →
    Ideal.span {j' (C'.equation p)} = Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} →
    σ (C'.equation p) = 0 →
    (∀ (s : S') (g : MvPowerSeries (Fin n) (WittVector p O)), Ideal.Quotient.mk _ g = σ s →
      MvPowerSeries.constantCoeff g - j' s ∈ Ideal.span {MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) →
    (∀ i ∈ C'.xs, ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
      (g : MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → Ideal.Quotient.mk _ g = σ (C'.coord i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.rescaleTeichmuller ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h))) (ψ g - j' (C'.coord i)) ≤ V.v (τ' i)) →
    ∃ Θ : Fin n' → MvPowerSeries (Fin n) (WittVector p O), (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) ∧
      ∀ s, Ideal.Quotient.mk _ (MvPowerSeries.subst Θ (J' s)) = σ s

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.QuotientLiftAndChartBallSupplement
