import Mathlib

universe u

namespace Foliation.Algebra

open IsLocalRing

noncomputable def toValuationSubringOfLeOne {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (h1 : ∀ r : R, v (algebraMap R K r) ≤ 1) :
    R →+* v.valuationSubring :=
  (algebraMap R K).codRestrict v.valuationSubring h1

noncomputable def residueFieldMapToValuation {R K : Type*} [CommRing R] [IsLocalRing R] [Field K]
    [Algebra R K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    (h1 : ∀ r : R, v (algebraMap R K r) ≤ 1)
    (hm : ∀ r ∈ maximalIdeal R, v (algebraMap R K r) < 1) :
    ResidueField R →+* ResidueField v.valuationSubring :=
  Ideal.Quotient.lift (maximalIdeal R)
    ((residue v.valuationSubring).comp (toValuationSubringOfLeOne v h1)) (by
      intro r hr
      rw [RingHom.comp_apply, residue_eq_zero_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h2 : v (algebraMap R K r) * v (w : K) = 1 := by
        have hk : (algebraMap R K r) * (w : K) = 1 := congrArg Subtype.val hw
        rw [← map_mul, hk, map_one]
      have h3 : v (w : K) ≤ 1 := w.2
      have h4 := hm r hr
      have : v (algebraMap R K r) * v (w : K) < 1 := mul_lt_one_of_lt_of_le h4 h3
      exact absurd h2 this.ne)

def IsDivisorialAtRegularCentre (k R : Type u) [Field k] [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    [Algebra k R] (v : Valuation (FractionRing R) (WithZero (Multiplicative ℤ))) : Prop :=
  ∃ (h1 : ∀ r : R, v (algebraMap R (FractionRing R) r) ≤ 1)
    (hm : ∀ r ∈ maximalIdeal R, v (algebraMap R (FractionRing R) r) < 1),
    (∀ c : k, c ≠ 0 → v (algebraMap R (FractionRing R) (algebraMap k R c)) = 1) ∧
    letI := (residueFieldMapToValuation v h1 hm).toAlgebra
    ∃ n : ℕ, ringKrullDim R = n ∧
      Algebra.trdeg (ResidueField R) (ResidueField v.valuationSubring) = ((n - 1 : ℕ) : Cardinal)

def WeakIzumiBound : Prop :=
  ∀ (k R : Type u) [Field k] [CharZero k] [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    [Algebra k R] [Algebra.EssFiniteType k R]
    (v : Valuation (FractionRing R) (WithZero (Multiplicative ℤ))),
    IsDivisorialAtRegularCentre k R v →
    ∃ q : ℕ, ∀ f : R, v (algebraMap R (FractionRing R) f) ≤ WithZero.exp (-(q : ℤ)) →
      f ∈ maximalIdeal R ^ 2

def NilpotentCotangentOfDerivationRaisesValuation : Prop :=
  ∀ (k R : Type u) [Field k] [CharZero k] [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    [Algebra k R] [Algebra.EssFiniteType k R]
    (v : Valuation (FractionRing R) (WithZero (Multiplicative ℤ))),
    IsDivisorialAtRegularCentre k R v →
    ∀ D : Derivation k R R,
      (∀ f : R, v (algebraMap R (FractionRing R) (D f)) ≤
        WithZero.exp (-1 : ℤ) * v (algebraMap R (FractionRing R) f)) →
      ∃ N : ℕ, ∀ f ∈ maximalIdeal R, (⇑D)^[N] f ∈ maximalIdeal R ^ 2

end Foliation.Algebra
