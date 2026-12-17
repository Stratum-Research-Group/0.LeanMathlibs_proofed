import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.DivisorialChartProperties
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

def AdjoinToricMonoidRelationsCompatible (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m₀ : ℕ) (sb : Fin ee → Λ)
    (t : Fin m₀ → Λ) (ph : Λ →+* Λ), FrobeniusLiftBase Λ p κ red sb t ph →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (A : Subalgebra Λ K) {r : ℕ}
    (Q Q' : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  ¬ IsUnit (p : Λ) → ToricAdicChart p A Q e α β → IsToric Q' → ∀ (hQQ' : Q ≤ Q'),
  ∀ (A' : Subalgebra Λ K), A' = Algebra.adjoin Λ ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) →
  ∀ (P' : Ideal A'), P'.IsPrime → unitMonomial e α ∈ nonUnitsIn (localizationAt A' P') →
  ∀ (W : Type u) [CommRing W] [IsDomain W] (θ : A →+* W) (χ : Multiplicative Q' →* W),
  (∀ (q : Fin r → ℤ) (hq : q ∈ Q) (hA : unitMonomial e q ∈ A), χ (Multiplicative.ofAdd ⟨q, hQQ' hq⟩) = θ ⟨unitMonomial e q, hA⟩) →
  (∀ (s : Finset Q') (a : Q' → A), IsUnitIn (localizationAt A' P') (∑ q ∈ s, unitMonomial e (q : Fin r → ℤ) * (a q : K)) →
    ∑ q ∈ s, χ (Multiplicative.ofAdd q) * θ (a q) ≠ 0) →
  ∀ (s : Finset Q') (a : Q' → A), ∑ q ∈ s, unitMonomial e (q : Fin r → ℤ) * (a q : K) = 0 →
    ∑ q ∈ s, χ (Multiplicative.ofAdd q) * θ (a q) = 0

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
