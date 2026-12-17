import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ClassSumNotMemNonunitMonomialIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A A' : Subalgebra Λ K) {r : ℕ}
    (Q Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → SubalgebraToricChart p A Q e α → SubalgebraToricChart p A' Q' e α → Q ≤ Q' →
  A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) →
  ∀ R ∈ spec A, ∀ R' ∈ spec A', R ≤ R' →
  ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
  ∀ (c : Finset (Fin r → ℤ)) (q₀ : Fin r → ℤ), q₀ ∈ s → c ⊆ s → (∀ q ∈ s, q ∈ c ↔ IsUnitIn R' (unitMonomial e (q - q₀))) →
    (∑ q ∈ c, unitMonomial e (q - q₀) * h q) ∉ nonunitMonomialIdeal R' e Q'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
