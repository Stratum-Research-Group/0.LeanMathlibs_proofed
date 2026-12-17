import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesLiftAndJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def IntegralClosureLiftsToQuotient (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (π₀ : O)
    (h : MvPowerSeries (Fin n) (WittVector p O))
    (ι : R →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})) (l : ℕ)
    (f : Fin (l + 1) → R) (a : O),
    V.v π₀ < 1 → a ≠ 0 → f 0 ≠ 0 →
    (∀ ε ψ (g : Fin (l + 1) → MvPowerSeries (Fin n) (WittVector p O)), IsOpenUnitBallPoint V ε ψ →
      (∀ i, Ideal.Quotient.mk _ (g i) = ι (f i)) →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (g 0)) = V.v a ∧ ∀ i, untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (g i)) ≤ V.v a) →
    ∃ κ : ↥(integralClosure ↥(Algebra.adjoin R (Set.range fun i =>
          algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)) →+*
        (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}),
      ∀ (r : R) (hr : algebraMap R (FractionRing R) r ∈ integralClosure ↥(Algebra.adjoin R (Set.range fun i =>
          algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)),
        κ ⟨_, hr⟩ = ι r

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
