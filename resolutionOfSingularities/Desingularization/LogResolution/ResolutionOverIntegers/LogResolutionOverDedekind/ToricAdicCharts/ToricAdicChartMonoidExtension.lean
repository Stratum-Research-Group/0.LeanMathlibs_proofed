import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChart
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def ToricAdicChartExtendMonoid (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K], ∀ (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
    (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → ToricAdicChart p A Q e α β →
  ∀ (Q' : AddSubmonoid (Fin r → ℤ)) (j : Fin r → ℤ), IsToric Q' → Q ≤ Q' → j ∈ Q →
    (∀ q' ∈ Q', ∃ c : ℕ, q' + c • j ∈ Q) →
    (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ∃ γ ∈ Q, γ - j ∈ Q' ∧ IsUnitIn R (unitMonomial e γ)) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) ∧
    Nonempty (ToricAdicChart p (Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q})) Q' e α β)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
