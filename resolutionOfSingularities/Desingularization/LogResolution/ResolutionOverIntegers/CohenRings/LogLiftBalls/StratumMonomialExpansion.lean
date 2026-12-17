import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.CompletionGaussNormConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

variable {n : ℕ} {S : Type w} [CommRing S]

noncomputable def vanishingLogCoordinates (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) : Finset (Fin n) :=
  C.xs.filter fun i => V.v (τ₀ i) < 1

noncomputable def vanishingLogCoordinateIdeal (V : PerfectCompleteValuation p O) (C : StrictLogChart p n S) (τ₀ : Fin n → O) : Ideal S :=
  Ideal.span (insert (p : S) (C.coord '' (vanishingLogCoordinates V C τ₀ : Set (Fin n))))

def MonomialExpansionModuloDivisor (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O), IsLift V C j τ₀ →
    ∀ s, (∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * s ∉ Ideal.span {C.definingEquation p}) →
    ∃ (t₀ : S) (E : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → S) (u : S),
      ¬ V.v (WittVector.constantCoeff (j t₀)) < 1 ∧
      (∀ a ∈ E, ∀ i, a i ≠ 0 → i ∈ vanishingLogCoordinates V C τ₀) ∧
      t₀ * s = (∑ a ∈ E, (∏ i, C.coord i ^ a i) * f a) + C.definingEquation p * u ∧
      ∀ a ∈ E, ∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * f a ∉ vanishingLogCoordinateIdeal V C τ₀

def StratumMapWellDefinedInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C j τ₀ → IsFormalExpansionMap C j J → ∀ f : S,
      (∀ I : Fin n →₀ ℕ, (∃ i ∈ vanishingLogCoordinates V C τ₀, I i ≠ 0) →
        V.v (WittVector.constantCoeff (MvPowerSeries.coeff I (J f))) < 1) ∧
      ((∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * f ∉ vanishingLogCoordinateIdeal V C τ₀) →
        ∃ I : Fin n →₀ ℕ, ¬ V.v (WittVector.constantCoeff (MvPowerSeries.coeff I (J f))) < 1)

def StratumMapInjective (V : PerfectCompleteValuation p O) (n : ℕ) (S : Type w) [CommRing S] : Prop :=
  ∀ (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C j τ₀ → IsFormalExpansionMap C j J → ∀ f : S,
      (∀ t, ¬ V.v (WittVector.constantCoeff (j t)) < 1 → t * f ∉ vanishingLogCoordinateIdeal V C τ₀) →
        ∃ I : Fin n →₀ ℕ, ¬ V.v (WittVector.constantCoeff (MvPowerSeries.coeff I (J f))) < 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
