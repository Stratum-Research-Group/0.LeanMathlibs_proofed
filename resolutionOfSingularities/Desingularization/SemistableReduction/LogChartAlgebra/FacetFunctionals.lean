import Desingularization.SemistableReduction.LogChartAlgebra.LocalToricStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

def IsFacetFunctional {r : ℕ} (M : Set (Fin r → ℤ)) (ψ : (Fin r → ℤ) →+ ℤ) : Prop :=
  (∀ a ∈ M, 0 ≤ ψ a) ∧ (∃ a ∈ M, ψ a = 1) ∧
    ∀ b, ψ b = 0 → ∃ a₁ ∈ M, ∃ a₂ ∈ M, ψ a₁ = 0 ∧ ψ a₂ = 0 ∧ b = a₁ - a₂

def IsFace {r : ℕ} (M F : Set (Fin r → ℤ)) : Prop :=
  F ⊆ M ∧ (0 : Fin r → ℤ) ∈ F ∧ (∀ a ∈ F, ∀ b ∈ F, a + b ∈ F) ∧ ∀ a ∈ M, ∀ b ∈ M, a + b ∈ F → a ∈ F

def saturationAddDifferences {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) : Set (Fin r → ℤ) :=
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
    ∀ j ∈ Γ, ∀ F' : Set (Fin r → ℤ), IsFace (saturationAddDifferences Q Γ j) F' → (∀ a ∈ Q, a ∈ F' → a = 0) →
      ∃ S' : Set ι, ¬ {i | 0 < w i} ⊆ S' ∧ (∃ b ∈ Q, ∀ i, φ i b = 0 ↔ i ∈ S') ∧ (∀ i ∈ S', φ i j = 0) ∧
        (∃ a ∈ saturationAddDifferences Q Γ j, (∀ i ∈ S', φ i a = 0) ∧ 0 < ψ₀ a) ∧
        IsFacetFunctional (saturationAddDifferences Q Γ j) ψ₀ ∧ (∀ a ∈ F', ψ₀ a = 0) ∧
        (∀ i ∈ S', IsFacetFunctional (saturationAddDifferences Q Γ j) (φ i) ∧ ∀ a ∈ F', φ i a = 0) ∧
        (∀ ψ, IsFacetFunctional (saturationAddDifferences Q Γ j) ψ → (∀ a ∈ F', ψ a = 0) → ψ = ψ₀ ∨ ∃ i ∈ S', ψ = φ i) ∧
        ∀ ψ, IsFacetFunctional (saturationAddDifferences Q Γ j) ψ → (∀ a ∈ saturationAddDifferences Q Γ j, (∀ i ∈ S', φ i a = 0) → ψ a = 0) → ∃ i ∈ S', ψ = φ i

variable (k : Type u) [Field k]

def ComponentsEqualChartFacets : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K)
  (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
  (a₀ : Fin r → ℤ), IsGoodModelOver X π₀ V → IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀ → Desingularization.LogRegularModels.spec A ⊆ V → ∀ R ∈ Desingularization.LogRegularModels.spec A,
  (∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
    (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → φ a = 0) ∧ ∀ a, ord (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a) = φ a) ∧
  (∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → φ a = 0) →
    ∃ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ a, ord (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a) = φ a) ∧
  (∀ ξ₁ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∀ ξ₂ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R,
    (∀ a, ord (Desingularization.LogRegularModels.pullback X π₀) ξ₁ (laurentMonomial e a) = ord (Desingularization.LogRegularModels.pullback X π₀) ξ₂ (laurentMonomial e a)) → ξ₁ = ξ₂) ∧
  ∀ a, (∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, 0 ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ (laurentMonomial e a)) →
    ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a₂) ∧ a = a₁ - a₂

def NormalizedBlowupChartEqAdjoinSaturation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
  (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ), IsEtaleLogChart π A e Q y W a₀ → Γ.Finite → Γ ⊆ Q → j ∈ Γ →
  ∃ M : AddSubmonoid (Fin r → ℤ), (M : Set (Fin r → ℤ)) = saturationAddDifferences Q Γ j ∧ M.FG ∧
    normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = laurentMonomial e a})

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
