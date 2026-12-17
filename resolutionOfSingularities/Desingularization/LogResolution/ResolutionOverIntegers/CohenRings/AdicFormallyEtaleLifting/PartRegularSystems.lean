import Mathlib

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

open IsLocalRing

def IsPartRegularSystemOfParameters {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (a : Fin n → R) : Prop :=
  (∀ i, a i ∈ maximalIdeal R) ∧
    ∀ c : Fin n → R, (∑ i, c i * a i) ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

abbrev spanRange {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) : Ideal R :=
  Ideal.span (Set.range a)

def PartRegularSystemAppendOfQuotient.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (n k : ℕ) (a : Fin n → R) (b : Fin k → R)
    [IsLocalRing (R ⧸ spanRange a)],
    IsPartRegularSystemOfParameters a → IsPartRegularSystemOfParameters (fun j => Ideal.Quotient.mk (spanRange a) (b j)) →
      IsPartRegularSystemOfParameters (Fin.append a b)

def PartRegularSystemQuotientOfAppend.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (n k : ℕ) (a : Fin n → R) (b : Fin k → R)
    [IsLocalRing (R ⧸ spanRange a)],
    IsPartRegularSystemOfParameters (Fin.append a b) → IsPartRegularSystemOfParameters (fun j => Ideal.Quotient.mk (spanRange a) (b j))

def RegularQuotientOfPartRegularSystem.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (n : ℕ) (a : Fin n → R),
    IsPartRegularSystemOfParameters a →
      IsRegularLocalRing (R ⧸ spanRange a) ∧ ringKrullDim (R ⧸ spanRange a) + n = ringKrullDim R

def PartRegularSystemOfRegularQuotient.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (n : ℕ) (a : Fin n → R),
    (∀ i, a i ∈ maximalIdeal R) → IsRegularLocalRing (R ⧸ spanRange a) →
      ringKrullDim (R ⧸ spanRange a) + n = ringKrullDim R → IsPartRegularSystemOfParameters a

def RegularQuotientOfRegularQuotientAppend.{u} : Prop :=
  ∀ (B : Type u) [CommRing B] [IsRegularLocalRing B] (r h : ℕ) (X : Fin r → B) (f : Fin h → B),
    (∀ i, X i ∈ maximalIdeal B) → (∀ j, f j ∈ maximalIdeal B) →
    IsRegularLocalRing (B ⧸ spanRange (Fin.append X f)) →
    ringKrullDim (B ⧸ spanRange (Fin.append X f)) + (r + h : ℕ) = ringKrullDim B →
      ∃ _ : IsRegularLocalRing (B ⧸ spanRange f),
        ringKrullDim (B ⧸ spanRange f) + h = ringKrullDim B ∧
        IsPartRegularSystemOfParameters (fun i => Ideal.Quotient.mk (spanRange f) (X i))

def RegularQuotientKernelPartRegularSystem.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (I : Ideal R), IsRegularLocalRing (R ⧸ I) →
    ∃ (k : ℕ) (a : Fin k → R), IsPartRegularSystemOfParameters a ∧ spanRange a = I ∧
      ringKrullDim (R ⧸ I) + k = ringKrullDim R

def PartRegularSystemCompInjective.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] (n m : ℕ) (a : Fin n → R) (e : Fin m → Fin n),
    Function.Injective e → IsPartRegularSystemOfParameters a → IsPartRegularSystemOfParameters (a ∘ e)

def NakayamaSpanEqOfInfLeMul.{u} : Prop :=
  ∀ (Q : Type u) [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q] (I J : Ideal Q) (n : ℕ)
    (f : Fin n → Q), J ≤ maximalIdeal Q → (∀ i, f i ∈ I) → I ≤ spanRange f ⊔ J → I ⊓ J ≤ J * I →
      spanRange f = I

noncomputable abbrev prodXPow (κ : Type*) [Field κ] {r : ℕ} (α : Fin r → ℕ) :
    MvPolynomial (Fin r) κ :=
  ∏ i, MvPolynomial.X i ^ α i

noncomputable def monomialQuotientAlgHom (κ : Type*) [Field κ] {O : Type*} [CommRing O] {r : ℕ} (x : Fin r → O)
    (α : Fin r → ℕ) [Algebra κ (O ⧸ Ideal.span {∏ i, x i ^ α i})] :
    (MvPolynomial (Fin r) κ ⧸ Ideal.span {prodXPow κ α}) →ₐ[κ] (O ⧸ Ideal.span {∏ i, x i ^ α i}) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun i => Ideal.Quotient.mk _ (x i)) (by
    intro g hg
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
    simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
    have e : (∏ i, (Ideal.Quotient.mk (Ideal.span {∏ i, x i ^ α i}) (x i)) ^ α i) =
        Ideal.Quotient.mk (Ideal.span {∏ i, x i ^ α i}) (∏ i, x i ^ α i) := by
      simp only [map_prod, map_pow]
    rw [e, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero])

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
