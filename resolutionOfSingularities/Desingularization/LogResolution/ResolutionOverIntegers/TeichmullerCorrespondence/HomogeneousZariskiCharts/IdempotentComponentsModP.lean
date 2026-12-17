import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

def IdempotentComponentModP {Λ : Type u} [CommRing Λ] {r N c : ℕ} (f : Fin c → PresentationRing Λ r N) (δ : PresentationRing Λ r N) (p : ℕ)
    (ε : LocalizedQuotientRing f δ) : Type u :=
  LocalizedQuotientRing f δ ⧸ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ), 1 - ε}

noncomputable instance instCommRingIdempotentComponentModP {Λ : Type u} [CommRing Λ] {r N c : ℕ} (f : Fin c → PresentationRing Λ r N)
    (δ : PresentationRing Λ r N) (p : ℕ) (ε : LocalizedQuotientRing f δ) : CommRing (IdempotentComponentModP f δ p ε) :=
  Ideal.Quotient.commRing _

noncomputable def idempotentComponentMk {Λ : Type u} [CommRing Λ] {r N c : ℕ} (f : Fin c → PresentationRing Λ r N) (δ : PresentationRing Λ r N) (p : ℕ)
    (ε : LocalizedQuotientRing f δ) : LocalizedQuotientRing f δ →+* IdempotentComponentModP f δ p ε :=
  Ideal.Quotient.mk _

def ExistsPrimitiveIdempotentModIdeal : Prop :=
  ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (I J : Ideal S), I ≤ J →
    (∀ e : S, e ^ 2 - e ∈ J → (∃ m : ℕ, e ^ m ∈ J) ∨ (∃ m : ℕ, (1 - e) ^ m ∈ J)) →
    ∃ ε : S, ε ^ 2 - ε ∈ I ∧ 1 - ε ∈ J ∧
      ∀ e : S, e ^ 2 - e ∈ I ⊔ Ideal.span {1 - ε} → e ∈ I ⊔ Ideal.span {1 - ε} ∨ 1 - e ∈ I ⊔ Ideal.span {1 - ε}

def IdempotentMemDegreeZero : Prop :=
  ∀ (R : Type u) [CommRing R] (n : ℕ) (σ : Type u) [SetLike σ R] [AddSubmonoidClass σ R] (𝒜 : (Fin n → ℤ) → σ)
    [GradedRing 𝒜] (e : R), IsIdempotentElem e → e ∈ 𝒜 0

def IsDomainOfConnectedLocallyDomain : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [Nontrivial R],
    (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) →
    (∀ (Q : Ideal R) [Q.IsPrime], IsDomain (Localization.AtPrime Q)) → IsDomain R

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
