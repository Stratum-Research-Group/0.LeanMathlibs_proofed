import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def rescaleByPolyradius {n : ℕ} (ρ : Fin n → O) :
    MvPowerSeries (Fin n) (WittVector p O) →+* MvPowerSeries (Fin n) (WittVector p O) :=
  MvPowerSeries.rescale (fun i => WittVector.teichmuller p (ρ i))

def JacobianDetGeProdRadii (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ : O) (ρ : Fin n → O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (E Θ : Fin n → MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 →
    (∀ i, MvPowerSeries.constantCoeff (E i) = 0) → (∀ k, MvPowerSeries.constantCoeff (Θ k) = 0) →
    (∀ i, MvPowerSeries.subst Θ (E i) - algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * MvPowerSeries.X i ∈
      Ideal.span {rescaleByPolyradius ρ (distinguishedPowerSeries π₀ h)}) →
    (∏ i, V.v (ρ i)) ≤ untiltNorm V (MvPowerSeries.constantCoeff (distinguishedPowerSeries π₀ h)) (jacobianDet E)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
