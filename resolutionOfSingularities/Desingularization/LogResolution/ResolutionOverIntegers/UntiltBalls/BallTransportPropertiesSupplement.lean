import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartUniquenessConditions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportPropertiesSupplement
section

open NNReal

universe u w w'

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointTransport (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (π₀ π₀' : O) (h h' u : MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → V.v π₀' < 1 → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) → IsUnit u →
    MvPowerSeries.subst E (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀' h' →
    ∀ (ε : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ^ 2 →
      ∃ (ε' : Fin n → O)
        (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε' ψ' ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε ∧
        Ideal.span {ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀' h')} = Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} ∧
        (∀ i, ψ' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) ∧
        ∀ (ε'' : Fin n → O)
          (ψ'' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε'' ψ'' →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε'' < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) →
          Ideal.span {ψ'' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀' h')} = Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)} →
          (∀ i, ψ'' (E i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}) →
          ∀ k, WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) ∈
            Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.JacDetIsIntrinsic (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] :
    Prop :=
  ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C'), ∃ D : S',
    ∀ (j' : S' →+* WittVector p O) (τ' : Fin n → O)
      (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
      (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J' → (∀ i, MvPowerSeries.constantCoeff (E i) = 0) →
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' D

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportPropertiesSupplement
