import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallJacobianProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def MemSpanOfVanishesOnBall (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)), V.v π₀ < 1 →
    (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ψ f ∈ Ideal.span {ψ (distinguishedPowerSeries π₀ h)}) → f ∈ Ideal.span {distinguishedPowerSeries π₀ h}

def UntiltRingMonicHasRoot (V : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots V → ∀ ξ : WittVector p O, IsDistinguished V ξ → ∀ f : Polynomial (UntiltRing V ξ), f.Monic → 0 < f.natDegree →
    ∃ x, f.eval x = 0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
