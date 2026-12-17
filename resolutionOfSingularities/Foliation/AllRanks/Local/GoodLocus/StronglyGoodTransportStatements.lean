import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open Statement.RationalCharts Statement.CompleteModels

def StronglyGoodTransport : Prop :=
  ∀ (k O O' : Type u) [Field k] [CommRing O] [Algebra k O] [IsLocalRing O] [CommRing O'] [Algebra k O']
    [IsLocalRing O'] (φ : O ≃ₐ[k] O') (TT : Submodule O (Derivation k O O))
    (TT' : Submodule O' (Derivation k O' O')),
    (∀ δ ∈ TT, ∃ δ' ∈ TT', ∀ a : O, δ' (φ a) = φ (δ a)) →
    (∀ δ' ∈ TT', ∃ δ ∈ TT, ∀ a : O, δ' (φ a) = φ (δ a)) →
    (IsStronglyGood TT ↔ IsStronglyGood TT')

def ValuationSpanLocalizeAway : Prop :=
  ∀ (k B L B' : Type u) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Field L] [Algebra k L] [Algebra B L]
    [IsFractionRing B L] [CommRing B'] [Algebra k B'] [Algebra B B'] [IsScalarTower k B B'] [Algebra B' L]
    [IsScalarTower B B' L] (g : B), IsLocalization.Away g B' →
  ∀ (TT : Submodule B (Derivation k B B)) (TT' : Submodule B' (Derivation k B' B')),
    TT' = Submodule.span B' {δ' | ∃ δ ∈ TT, ∀ b : B, δ' (algebraMap B B' b) = algebraMap B B' (δ b)} →
  ∀ μ : AddValuation L (WithTop ℤ), (∀ b : B, 0 ≤ μ (algebraMap B L b)) → μ (algebraMap B L g) = 0 →
    (PreservingDerivationsInValuationSpan μ TT ↔ PreservingDerivationsInValuationSpan μ TT')

def CentredIffValuationDominates : Prop :=
  ∀ (B L : Type u) [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
    (μ : AddValuation L (WithTop ℤ)) (Q : Ideal B), Q.IsPrime →
    (IsCentredAt μ Q ↔
      ValuationDominates μ {x : L | ∃ a b : B, b ∉ Q ∧ x = algebraMap B L a / algebraMap B L b})

end Foliation.AllRanks.Local.GoodLocus
