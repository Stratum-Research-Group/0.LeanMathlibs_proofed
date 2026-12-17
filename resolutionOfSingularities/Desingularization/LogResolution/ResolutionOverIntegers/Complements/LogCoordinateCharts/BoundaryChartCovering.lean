import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ]

def BoundaryPointsFiniteChartCover : Prop :=
  IsNoetherianRing Λ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j) (m : ℕ) (h : Fin m → K)
    (U : Subalgebra Λ K → Subalgebra Λ K),
    (∀ x ∈ F.X, (1 : K) ∉ F.π x → (∀ i, h i ∈ x) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (U x) ∧ spec (U x) ⊆ F.X ∧ x ∈ spec (U x)) →
    ∃ s : Finset (Subalgebra Λ K), (∀ y ∈ s, y ∈ F.X ∧ (1 : K) ∉ F.π y ∧ ∀ i, h i ∈ y) ∧
      ∀ x ∈ F.X, (1 : K) ∉ F.π x → (∀ i, h i ∈ x) → ∃ y ∈ s, x ∈ spec (U y)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
