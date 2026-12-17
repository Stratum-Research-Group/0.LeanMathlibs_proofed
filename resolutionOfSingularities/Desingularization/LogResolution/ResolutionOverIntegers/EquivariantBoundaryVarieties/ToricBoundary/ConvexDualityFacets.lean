import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BoundaryComponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones

def ConvexDualityForFaces : Prop := ∀ (r : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (U : Set (Fin r → ℤ)), IsToric Q →
  (0 : Fin r → ℤ) ∈ U → (∀ a ∈ Q, ∀ b ∈ Q, (a + b ∈ U ↔ a ∈ U ∧ b ∈ U)) → ∀ a : Fin r → ℤ,
  (∀ φ : (Fin r → ℤ) →+ ℤ, IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ u ∈ Q, u ∈ U → φ u = 0) → 0 ≤ φ a) →
  ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, a₂ ∈ U ∧ a = a₁ - a₂

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
