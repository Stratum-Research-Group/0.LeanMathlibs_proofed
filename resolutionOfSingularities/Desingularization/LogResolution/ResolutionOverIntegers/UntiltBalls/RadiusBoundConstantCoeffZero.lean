import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

namespace UntiltNormBallRadiusBound

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_le_ballRadius_of_constantCoeff_eq_zero (V : PerfectCompleteValuation p O) {n : ℕ} (g : MvPowerSeries (Fin n) (WittVector p O))
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (ξ : WittVector p O) (hg : MvPowerSeries.constantCoeff g = 0) (hψ : IsOpenUnitBallPoint V ε ψ) :
    untiltNorm V ξ (ψ g) ≤ ballRadius V ε := by
  obtain ⟨c, hc, hci⟩ := BallRadius.exists_valuation_eq_ballRadius V ε
  have hmem := BallRadius.mem_span_of_isOpenUnitBallPoint V g hg ε ψ hψ c hci
  have hspan : ψ g ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
    Ideal.span_mono (by simp) hmem
  rw [← hc]
  exact BallRadius.untiltNorm_le_of_mem_span V hspan

end UntiltNormBallRadiusBound

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem normLeRadiusOfConstantCoeffZero (V : PerfectCompleteValuation p O) (n : ℕ) : NormLeRadiusOfConstantCoeffZero V n := by
  intro g ε ψ ξ hg hψ _
  exact UntiltNormBallRadiusBound.untiltNorm_le_ballRadius_of_constantCoeff_eq_zero V g ε ψ ξ hg hψ

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
