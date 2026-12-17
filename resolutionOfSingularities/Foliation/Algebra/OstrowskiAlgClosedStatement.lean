import Mathlib

universe u w

namespace Foliation.Algebra

def AlgClosedOfHenselianDivisibleAlgClosedResidue : Prop :=
  ∀ (K : Type u) [Field K] (Γ : Type w) [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
    HenselianLocalRing v.valuationSubring →
    CharZero (IsLocalRing.ResidueField v.valuationSubring) →
    IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) →
    (∀ x : K, x ≠ 0 → ∀ n : ℕ, 0 < n → ∃ y : K, v y ^ n = v x) →
    IsAlgClosed K

end Foliation.Algebra
