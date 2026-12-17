import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ZerosOnLineBalls
section

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ExistsZeroOnLineBall : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (π₀ : O) (h g : MvPowerSeries (Fin 1) (WittVector p O)), V.v π₀ < 1 →
  ∀ (ε₁ : Fin 1 → O) (ψ₁ ψ₀ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε₁ ψ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 ψ₀ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ₀ g) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ₁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ₁ g) →
    ∃ (ε : Fin 1 → O) (ψ : MvPowerSeries (Fin 1) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ g) = 0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrincipleOnBalls.ZerosOnLineBalls
