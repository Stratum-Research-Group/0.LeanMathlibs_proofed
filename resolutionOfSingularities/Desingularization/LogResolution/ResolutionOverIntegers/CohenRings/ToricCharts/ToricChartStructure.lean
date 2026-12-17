import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

def toricChartStructure (Λ : Type u) [CommRing Λ] : ToricLogChart.EtaleChartStructure Λ where
  ok := @fun _K _ _ _ A _r _ _ e Q _ _ a₀ =>
    ∃ p : ℕ, p.Prime ∧ ¬ IsUnit (p : Λ) ∧ Nonempty (SubalgebraToricChart p A Q e a₀)

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ToricChartFaceIdealIsPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (α : Fin r → ℤ), ¬ IsUnit (p : Λ) → SubalgebraToricChart p A Q e α → ∀ R ∈ spec A, ∀ F : AddSubmonoid (Fin r → ℤ),
  F ≤ Q → (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → a ∈ F) →
  (Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a}).IsPrime

def ToricChartComponentsAreFacets : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (π : IdealSheaf Λ K) (V : PointSpace Λ K) (A : Subalgebra Λ K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ), ¬ IsUnit (p : Λ) → IsNormalVariety V → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
  SubalgebraToricChart p A Q e α → (∀ R ∈ spec A, radicalIn R (π R) = radicalIn R {unitMonomial e α}) → spec A ⊆ V → ∀ R ∈ spec A,
  (∀ ξ ∈ ToricResolution.components V π R, ∃ φ : (Fin r → ℤ) →+ ℤ, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) φ ∧
    (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) ∧ ∀ a, ToricResolution.ord π ξ (unitMonomial e a) = φ a) ∧
  (∀ φ : (Fin r → ℤ) →+ ℤ, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) φ → (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → φ a = 0) →
    ∃ ξ ∈ ToricResolution.components V π R, ∀ a, ToricResolution.ord π ξ (unitMonomial e a) = φ a) ∧
  (∀ ξ₁ ∈ ToricResolution.components V π R, ∀ ξ₂ ∈ ToricResolution.components V π R,
    (∀ a, ToricResolution.ord π ξ₁ (unitMonomial e a) = ToricResolution.ord π ξ₂ (unitMonomial e a)) → ξ₁ = ξ₂) ∧
  ∀ a, (∀ ξ ∈ ToricResolution.components V π R, 0 ≤ ToricResolution.ord π ξ (unitMonomial e a)) →
    ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, IsUnitIn R (unitMonomial e a₂) ∧ a = a₁ - a₂

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
