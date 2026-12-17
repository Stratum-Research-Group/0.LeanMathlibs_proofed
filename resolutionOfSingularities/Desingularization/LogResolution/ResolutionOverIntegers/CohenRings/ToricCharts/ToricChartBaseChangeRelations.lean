import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart

universe u

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

def ToricChartBaseChangeRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ}
    (Q Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → SubalgebraToricChart p A Q e α → IsToric Q' → ∀ (hQQ' : Q ≤ Q'), IsInterior Q' α →
  ∀ (W : Type u) [CommRing W] (θ : A →+* W) (χ : Multiplicative Q' →* W),
  (∀ (q : Fin r → ℤ) (hq : q ∈ Q) (hA : unitMonomial e q ∈ A), χ (Multiplicative.ofAdd ⟨q, hQQ' hq⟩) = θ ⟨unitMonomial e q, hA⟩) →
  ∀ (s : Finset Q') (a : Q' → A), ∑ q ∈ s, unitMonomial e (q : Fin r → ℤ) * (a q : K) = 0 →
    ∑ q ∈ s, χ (Multiplicative.ofAdd q) * θ (a q) = 0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
