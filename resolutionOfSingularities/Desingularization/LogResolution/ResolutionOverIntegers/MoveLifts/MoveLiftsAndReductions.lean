import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u w w'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

def IsAdmissible (V : PerfectCompleteValuation p O) (C : LogChart n S) (τ₀ ξ : Fin n → O) : Prop := ∀ i ∈ C.xs, V.v (ξ i) = V.v (τ₀ i)

noncomputable def logMonomial (C : LogChart n S) (ξ : Fin n → O) : O := ∏ i, ξ i ^ C.α i

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

def IsMoveLift (V : PerfectCompleteValuation p O) (CB : LogChart nB SB) (N : ℕ) (j : SB →+* WittVector p O) (β : Fin nB → O)
    (j' : SB →+* WittVector p O) : Prop :=
  HasSameCenter V j j' ∧ ∀ i, j' (CB.coord i) = j (CB.coord i) + j (CB.logCoordOrOne i) * j (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i)

def IsNear (V : PerfectCompleteValuation p O) (CB : LogChart nB SB) (N : ℕ) {l : ℕ} (j₁ j₂ : SB →+* WittVector p O)
    (g₁ g₂ : Fin l → WittVector p O) (π₁ : ℝ≥0) : Prop :=
  HasSameCenter V j₁ j₂ ∧ chartDist V CB j₁ j₂ ≤ π₁ ^ (N + 1) ∧
    ∀ a, untiltNorm V (j₂ (CB.equation p)) (g₂ a - g₁ a) ≤ π₁ * untiltNorm V (j₂ (CB.equation p)) (g₁ a)
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
