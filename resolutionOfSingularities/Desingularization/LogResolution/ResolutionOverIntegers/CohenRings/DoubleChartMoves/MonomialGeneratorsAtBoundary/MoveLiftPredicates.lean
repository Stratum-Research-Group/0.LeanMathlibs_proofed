import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Mathlib.RingTheory.LaurentSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

def monomials {A : Type u} [CommRing A] (X : Finset A) (ν : Aˣ) : Set A :=
  {μ | ∃ (a : A → ℕ) (k : ℤ), μ = (∏ x ∈ X, x ^ a x) * ((ν ^ k : Aˣ) : A)}

def GradedMonomialNakayama : Prop := ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜]
  (X : Finset A) (ν : Aˣ) (d : ℕ), (∀ x ∈ X, ∃ i, x ∈ 𝒜 i) → 1 ≤ d → (ν : A) ∈ 𝒜 d →
  (∀ (i : ℤ) (c : A), c ∈ 𝒜 i → ∃ (k : ℤ) (c₀ : A), c₀ ∈ 𝒜 0 ∧ c - c₀ * ((ν ^ k : Aˣ) : A) ∈ Ideal.span (X : Set A)) →
  ∀ l : ℤ, ∃ f₀ : A, f₀ ∈ 𝒜 0 ∧ f₀ - 1 ∈ Ideal.span (X : Set A) ∧
    ∃ μs : Finset A, (∀ μ ∈ μs, μ ∈ 𝒜 l ∧ μ ∈ monomials X ν) ∧ ∀ c ∈ 𝒜 l, f₀ * c ∈ Ideal.span (μs : Set A)

section
variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [CharP O p] [PerfectRing O p]

def IsMoveLift (V : PerfectCompleteValuation p O) {nB : ℕ} {SB : Type u} [CommRing SB] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ)
    (j : SB →+* WittVector p O) (β : Fin nB → O) (j' : SB →+* WittVector p O) : Prop :=
  (∃ ϖ : O, V.v ϖ < 1 ∧ ∀ s, j' s - j s ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O))) ∧
    ∀ i, j' (CB.coord i) = j (CB.coord i) + j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i)

def MoveLiftUnique (V : PerfectCompleteValuation p O) : Prop :=
  ∀ {nB : ℕ} {SB : Type u} [CommRing SB] (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (jB j₁ j₂ : SB →+* WittVector p O)
    (β : Fin nB → O), IsMoveLift V CB N jB β j₁ → IsMoveLift V CB N jB β j₂ → j₁ = j₂
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts
