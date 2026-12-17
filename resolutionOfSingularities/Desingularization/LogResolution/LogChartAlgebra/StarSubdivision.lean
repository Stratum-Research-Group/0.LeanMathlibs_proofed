import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.CommutativeAlgebra.StarSubdivisionDefs
open scoped BigOperators
namespace Desingularization.LogResolution.BirationalAlgebra.ToricFans

def IsFacetFunctional {r : ℕ} (M : Set (Fin r → ℤ)) (ψ : (Fin r → ℤ) →+ ℤ) : Prop :=
  (∀ a ∈ M, 0 ≤ ψ a) ∧ (∃ a ∈ M, ψ a = 1) ∧
    ∀ b, ψ b = 0 → ∃ a₁ ∈ M, ∃ a₂ ∈ M, ψ a₁ = 0 ∧ ψ a₂ = 0 ∧ b = a₁ - a₂

def IsFace {r : ℕ} (M F : Set (Fin r → ℤ)) : Prop :=
  F ⊆ M ∧ (0 : Fin r → ℤ) ∈ F ∧ (∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) ∧ ∀ a ∈ M, ∀ b ∈ M, a + b ∈ F → a ∈ F

def saturationClosure {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) : Set (Fin r → ℤ) :=
  {a | ∃ n : ℕ, 0 < n ∧ n • a ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ)}

def StarSubdivisionNormalFan : Prop := ∀ (r : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (ι : Type) [Fintype ι]
  (φ : ι → ((Fin r → ℤ) →+ ℤ)) (w : ι → ℚ),
  Q.FG → (∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a) → (∀ a ∈ Q, -a ∈ Q → a = 0) → Function.Injective φ →
  (∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) → (∀ i, 0 ≤ w i) → 2 ≤ {i | 0 < w i}.ncard →
  (∃ b ∈ Q, ∀ i, φ i b = 0 ↔ 0 < w i) → (∀ a, ∃ z : ℤ, ∑ i, w i * (φ i a : ℚ) = z) →
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ c : ℕ, 0 < c ∧ ∃ ψ₀ : (Fin r → ℤ) →+ ℤ, (∀ a, (c : ℚ) * ψ₀ a = ∑ i, w i * (φ i a : ℚ)) ∧
  ∀ N : ℕ, 0 < N → N₀ ∣ N → ∃ Γ : Set (Fin r → ℤ), Γ.Finite ∧
    (∀ g ∈ Γ, g ∈ Q ∧ (N : ℚ) ≤ ∑ i, w i * (φ i g : ℚ)) ∧
    (∀ a ∈ Q, (N : ℚ) ≤ ∑ i, w i * (φ i a : ℚ) → ∃ g ∈ Γ, a - g ∈ Q) ∧
    ∀ j ∈ Γ, ∀ F' : Set (Fin r → ℤ), IsFace (saturationClosure Q Γ j) F' → (∀ a ∈ Q, a ∈ F' → a = 0) →
      ∃ S' : Set ι, ¬ {i | 0 < w i} ⊆ S' ∧ (∃ b ∈ Q, ∀ i, φ i b = 0 ↔ i ∈ S') ∧ (∀ i ∈ S', φ i j = 0) ∧
        (∃ a ∈ saturationClosure Q Γ j, (∀ i ∈ S', φ i a = 0) ∧ 0 < ψ₀ a) ∧
        IsFacetFunctional (saturationClosure Q Γ j) ψ₀ ∧ (∀ a ∈ F', ψ₀ a = 0) ∧
        (∀ i ∈ S', IsFacetFunctional (saturationClosure Q Γ j) (φ i) ∧ ∀ a ∈ F', φ i a = 0) ∧
        (∀ ψ, IsFacetFunctional (saturationClosure Q Γ j) ψ → (∀ a ∈ F', ψ a = 0) → ψ = ψ₀ ∨ ∃ i ∈ S', ψ = φ i) ∧
        ∀ ψ, IsFacetFunctional (saturationClosure Q Γ j) ψ → (∀ a ∈ saturationClosure Q Γ j, (∀ i ∈ S', φ i a = 0) → ψ a = 0) → ∃ i ∈ S', ψ = φ i

end Desingularization.LogResolution.BirationalAlgebra.ToricFans
