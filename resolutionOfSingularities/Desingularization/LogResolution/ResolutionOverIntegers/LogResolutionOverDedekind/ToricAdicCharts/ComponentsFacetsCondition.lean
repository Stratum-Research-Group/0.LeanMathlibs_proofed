import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.DivisorialChartProperties
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def ComponentsEqFacets (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (π : IdealSheaf Λ K) {m : ℕ} (D : Fin m → Set (Subalgebra Λ K)) (V : PointSpace Λ K) (A : Subalgebra Λ K)
    {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → IsNormalVariety V → spec A ⊆ V → ToricAdicChart p A Q e α β →
  IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → IsCentredShrunk R A Q e →
  (∀ ξ ∈ ToricResolution.components V (boundaryIdealWithDivisors π D) R, ∃ φ : (Fin r → ℤ) →+ ℤ, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
    (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧ (∀ a, ToricResolution.ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a) ∧
    ((1 : K) ∉ π ξ ↔ φ α ≠ 0)) ∧
  (∀ φ : (Fin r → ℤ) →+ ℤ, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
    ∃ ξ ∈ ToricResolution.components V (boundaryIdealWithDivisors π D) R, ∀ a, ToricResolution.ord (boundaryIdealWithDivisors π D) ξ (unitMonomial e a) = φ a)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
