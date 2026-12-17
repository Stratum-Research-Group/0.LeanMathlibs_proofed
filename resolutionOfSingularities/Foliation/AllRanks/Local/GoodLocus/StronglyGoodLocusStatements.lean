import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.Statement.LogCanonicalModification
import Foliation.Statement.AnyRankReduction
import Foliation.AllRanks.Local.GoodLocus.CotangentActionStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts Statement.CompleteModels Foliation.Statement

section Defs

variable {k B L : Type*} [Field k] [CommRing B] [Algebra k B] [Field L] [Algebra k L] [Algebra B L]

def ExtendsDerivation (θ : Derivation k L L) (δ : Derivation k B B) : Prop :=
  ∀ b : B, θ (algebraMap B L b) = algebraMap B L (δ b)

def fractionFieldExtensions (TT : Submodule B (Derivation k B B)) : Set (Derivation k L L) :=
  {θ | ∃ δ ∈ TT, ExtendsDerivation θ δ}

def PreservesValuation (μ : AddValuation L (WithTop ℤ)) (θ : Derivation k L L) : Prop :=
  ∀ f : L, μ f ≤ μ (θ f)

def InValuationRingSpan (μ : AddValuation L (WithTop ℤ)) (TT : Submodule B (Derivation k B B)) (θ : Derivation k L L) : Prop :=
  ∃ (n : ℕ) (a : Fin n → L) (D : Fin n → Derivation k L L),
    (∀ i, 0 ≤ μ (a i)) ∧ (∀ i, D i ∈ fractionFieldExtensions TT) ∧ θ = ∑ i, a i • D i

def PreservingDerivationsInValuationSpan (μ : AddValuation L (WithTop ℤ)) (TT : Submodule B (Derivation k B B)) : Prop :=
  ∀ θ ∈ Submodule.span L (fractionFieldExtensions (L := L) TT), PreservesValuation μ θ → InValuationRingSpan μ TT θ

def IsCentredAt (μ : AddValuation L (WithTop ℤ)) (Q : Ideal B) : Prop :=
  ∀ b : B, 0 ≤ μ (algebraMap B L b) ∧ (0 < μ (algebraMap B L b) ↔ b ∈ Q)

end Defs

def StronglyGoodImpliesValuationSpan : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]
    (p : Ideal B) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    IsStronglyGood (localizeDerivationModule TT p) →
    ∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → IsCentredAt μ p → PreservingDerivationsInValuationSpan μ TT

def ValuationSpanImpliesStronglyGood : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]
    (p : Ideal B) [p.IsMaximal], IsRegularLocalRing (Localization.AtPrime p) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    (∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → IsCentredAt μ p → PreservingDerivationsInValuationSpan μ TT) →
    IsStronglyGood (localizeDerivationModule TT p)

def StronglyGoodIffAtClosedPoints : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (P : Ideal B) [P.IsPrime], ∃ g : B, g ∉ P ∧
      (IsStronglyGood (localizeDerivationModule TT P) ↔ ∃ (M : Ideal B) (_ : M.IsMaximal), P ≤ M ∧ g ∉ M ∧ IsStronglyGood (localizeDerivationModule TT M)) ∧
      (IsStronglyGood (localizeDerivationModule TT P) ↔
        ∃ h : B, h ∉ P ∧ ∀ (M : Ideal B) [M.IsMaximal], P ≤ M → g ∉ M → h ∉ M → IsStronglyGood (localizeDerivationModule TT M))

def ClosedStronglyGoodPointsConstructible : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∃ (n : ℕ) (I : Fin n → Ideal B) (g : Fin n → B), ∀ (M : Ideal B) [M.IsMaximal],
      IsStronglyGood (localizeDerivationModule TT M) ↔ ∃ i, I i ≤ M ∧ g i ∉ M

def StronglyGoodClosedPointsDescription : Prop := StronglyGoodIffAtClosedPoints.{u} ∧ ClosedStronglyGoodPointsConstructible.{u}

def StronglyGoodLocusOpen : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (Q : Ideal B) [Q.IsPrime], IsStronglyGood (localizeDerivationModule TT Q) →
      ∃ g : B, g ∉ Q ∧ ∀ (Q' : Ideal B) [Q'.IsPrime], g ∉ Q' → IsStronglyGood (localizeDerivationModule TT Q')

def ValuationSpanOnStronglyGoodLocus : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ∀ (Q : Ideal B) [Q.IsPrime], IsStronglyGood (localizeDerivationModule TT Q) →
    ∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → IsCentredAt μ Q → PreservingDerivationsInValuationSpan μ TT

def ValuationSpanIffStronglyGoodAtClosedPoints : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L],
    (∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q)) →
    ∀ TT : Submodule B (Derivation k B B), Module.Free B TT → Module.Finite B TT → IsInvolutive TT →
    ((∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → (∃ (Q : Ideal B), Q.IsPrime ∧ IsCentredAt μ Q) →
        PreservingDerivationsInValuationSpan μ TT) ↔ ∀ (M : Ideal B) [M.IsMaximal], IsStronglyGood (localizeDerivationModule TT M)) ∧
    ((∀ (M : Ideal B) [M.IsMaximal], IsStronglyGood (localizeDerivationModule TT M)) ↔ ∀ (Q : Ideal B) [Q.IsPrime], IsStronglyGood (localizeDerivationModule TT Q))

end Foliation.AllRanks.Local.GoodLocus
