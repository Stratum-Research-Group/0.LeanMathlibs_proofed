import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

def ToricFaceDuality : Prop := ∀ {n : ℕ} (Q : AddSubmonoid (Fin n → ℤ)) (F : Set (Fin n → ℤ)), IsToric Q → F ⊆ Q →
  (0 : Fin n → ℤ) ∈ F → (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F ↔ a ∈ F ∧ b ∈ F) →
  ∀ w : Fin n → ℤ, (∀ lam : (Fin n → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ F, lam q = 0) →
    (∀ q ∈ Q, q ∉ F → 0 < lam q) → 0 ≤ lam w) →
  ∃ b ∈ Q, ∃ f ∈ F, w + f = b

def LaurentLocalizationIntegrallyClosed (k : Type u) [CommRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K']
  [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] {l : ℕ} (t : Fin l → K'ˣ),
  AlgebraicIndependent K (fun i => (t i : K')) → IntermediateField.adjoin K (Set.range fun i => (t i : K')) = ⊤ →
  ∀ A : Subalgebra k K, (∀ x : K, IsIntegral A x → x ∈ A) → (∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
  ∀ g ∈ A, g ≠ 0 →
  ∀ x : K', IsIntegral (Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K'))) x →
    x ∈ Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K'))

def LaurentMonomialsLinearIndependent : Prop := ∀ (K K' : Type u) [Field K] [Field K'] [Algebra K K'] {l : ℕ} (t : Fin l → K'ˣ),
  AlgebraicIndependent K (fun i => (t i : K')) → ∀ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K),
  ∑ d ∈ D, algebraMap K K' (c d) * unitMonomial t d = 0 → ∀ d ∈ D, c d = 0

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
