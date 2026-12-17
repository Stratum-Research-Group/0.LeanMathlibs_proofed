import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus Statement.CompleteModels

def CentredMonomialValuationExists : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]
    (Q : Ideal B) [Q.IsPrime], ¬ Q.IsMaximal →
    ∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → IsCentredAt μ Q →
    ∀ θ : Derivation k L L, PreservesValuation μ θ →
    ∀ s : L, μ s = ((1 : ℤ) : WithTop ℤ) →
    ∀ (r : ℕ) (v : Fin r → L), (∀ i, μ (v i) = 0) →
    ∀ h : B, h ∉ Q → ∀ N : ℕ, 1 ≤ N →
    ∃ (p : Ideal B) (_ : p.IsMaximal), Q ≤ p ∧ h ∉ p ∧
      ∃ μ' : AddValuation L (WithTop ℤ), IsDivisorial k μ' ∧ IsCentredAt μ' p ∧
        μ' s = ((N : ℤ) : WithTop ℤ) ∧ (∀ i, μ' (v i) = 0) ∧ ∀ f : L, μ' f ≤ μ' (θ f) + 1

end Foliation.AllRanks.Local.GoodLocus
