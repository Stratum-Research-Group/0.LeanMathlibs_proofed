import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.VanishingOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def LocalRingToCompletionInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C j τ₀ → IsFormalExpansionMap C j J → ∀ s, J s ∈ Ideal.span {J (C.definingEquation p)} →
    ∃ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 ∧ t * s ∈ Ideal.span {C.definingEquation p}

def GaussNormNeZeroOfLocal (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ρ : O),
    IsLift V C j τ₀ → IsFormalExpansionMap C j J → ρ ≠ 0 → V.v ρ < 1 →
    ∀ s, (∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * s ∉ Ideal.span {C.definingEquation p}) →
      gaussNorm V (rescaleByTeichmuller ρ (J (C.definingEquation p))) (rescaleByTeichmuller ρ (J s)) ≠ 0

def GaussNormLaurentOpenPolydisc (V : PerfectCompleteValuation p O) (n : ℕ) : Prop :=
  ∀ (π₀ ρ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (l : ℕ)
    (F : (Fin l →₀ ℤ) →₀ MvPowerSeries (Fin n) (WittVector p O)),
    V.v π₀ < 1 → ρ ≠ 0 → V.v ρ < 1 →
    IsLUB ((fun q : (Fin n → O) × (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
        × (Fin l → Oˣ) =>
        untiltNorm V (q.2.1 (distinguishedPowerSeries π₀ h))
          (F.sum fun J g => q.2.1 g * ((∏ i, (Units.map (WittVector.teichmuller p) (q.2.2 i)) ^ (J i) :
            (WittVector p O)ˣ) : WittVector p O))) ''
        {q | IsOpenUnitBallPoint V q.1 q.2.1 ∧ ballRadius V q.1 < V.v ρ ∧ ∀ i, V.v ((q.2.2 i : O) - 1) < 1})
      (F.support.sup fun J => gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ (F J)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
