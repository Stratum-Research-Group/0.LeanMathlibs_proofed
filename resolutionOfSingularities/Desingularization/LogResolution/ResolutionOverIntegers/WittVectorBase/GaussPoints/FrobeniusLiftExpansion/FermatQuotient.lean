import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UnitJacobianMinorCases
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UnitJacobianMinorExistence
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors.FermatQuotient
open MvPolynomial
universe u

noncomputable def expandMap {Λ : Type u} [CommRing Λ] {N : ℕ} (p : ℕ) (φ : Λ →+* Λ) :
    MvPolynomial (Fin N) Λ →+* MvPolynomial (Fin N) Λ :=
  (MvPolynomial.expand (σ := Fin N) (R := Λ) p).toRingHom.comp (MvPolynomial.map φ)

theorem expandMap_apply {Λ : Type u} [CommRing Λ] {N : ℕ} (p : ℕ) (φ : Λ →+* Λ) (g : MvPolynomial (Fin N) Λ) :
    expandMap p φ g = MvPolynomial.expand p (MvPolynomial.map φ g) := rfl

theorem expandMap_C {Λ : Type u} [CommRing Λ] {N : ℕ} (p : ℕ) (φ : Λ →+* Λ) (x : Λ) :
    expandMap (N := N) p φ (C x) = C (φ x) := by
  rw [expandMap_apply, map_C, expand_C]

theorem expandMap_X {Λ : Type u} [CommRing Λ] {N : ℕ} (p : ℕ) (φ : Λ →+* Λ) (i : Fin N) :
    expandMap (N := N) p φ (X i) = X i ^ p := by
  rw [expandMap_apply, map_X, expand_X]

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [CharZero Λ] {p : ℕ} [hp : Fact p.Prime] {N : ℕ} {φ : Λ →+* Λ}

theorem dvd_expandMap_sub_pow (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) (g : MvPolynomial (Fin N) Λ) :
    (p : MvPolynomial (Fin N) Λ) ∣ expandMap (N := N) p φ g - g ^ p := by
  induction g using MvPolynomial.induction_on with
  | C x =>
    obtain ⟨y, hy⟩ := hF x
    refine ⟨-C y, ?_⟩
    rw [expandMap_C, ← map_pow, ← map_sub,
      show (p : MvPolynomial (Fin N) Λ) = C (p : Λ) from (map_natCast C p).symm, ← map_neg, ← map_mul]
    congr 1
    linear_combination -hy
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out a b
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    refine ⟨x + y - a * b * r, ?_⟩
    rw [map_add, hr]
    linear_combination hx + hy
  | mul_X a i ha =>
    obtain ⟨x, hx⟩ := ha
    refine ⟨X i ^ p * x, ?_⟩
    rw [map_mul, expandMap_X, mul_pow]
    linear_combination X i ^ p * hx

theorem natCast_ne_zero : (p : MvPolynomial (Fin N) Λ) ≠ 0 := by
  rw [← map_natCast (C : Λ →+* MvPolynomial (Fin N) Λ)]
  exact fun h => (Nat.cast_ne_zero.2 hp.out.ne_zero) ((MvPolynomial.C_eq_zero).1 h)

noncomputable def fermatQuotient (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) (g : MvPolynomial (Fin N) Λ) :
    MvPolynomial (Fin N) Λ := Classical.choose (dvd_expandMap_sub_pow hF g)

theorem mul_fermatQuotient (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) (g : MvPolynomial (Fin N) Λ) :
    (p : MvPolynomial (Fin N) Λ) * fermatQuotient hF g = expandMap (N := N) p φ g - g ^ p :=
  (Classical.choose_spec (dvd_expandMap_sub_pow hF g)).symm

theorem eq_fermatQuotient_of_mul_eq (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) {g d : MvPolynomial (Fin N) Λ}
    (h : (p : MvPolynomial (Fin N) Λ) * d = expandMap (N := N) p φ g - g ^ p) : d = fermatQuotient hF g :=
  mul_left_cancel₀ natCast_ne_zero (h.trans (mul_fermatQuotient hF g).symm)

theorem fermatQuotient_mul (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) (a b : MvPolynomial (Fin N) Λ) :
    fermatQuotient hF (a * b) = expandMap (N := N) p φ a * fermatQuotient hF b + b ^ p * fermatQuotient hF a := by
  symm; apply eq_fermatQuotient_of_mul_eq hF
  rw [map_mul, mul_pow]
  linear_combination expandMap (N := N) p φ a * mul_fermatQuotient hF b + b ^ p * mul_fermatQuotient hF a

theorem exists_fermatQuotient_add (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) (a b : MvPolynomial (Fin N) Λ) :
    ∃ r, fermatQuotient hF (a + b) = fermatQuotient hF a + fermatQuotient hF b - a * b * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out a b
  refine ⟨r, ?_⟩
  symm; apply eq_fermatQuotient_of_mul_eq hF
  rw [map_add, hr]
  linear_combination mul_fermatQuotient hF a + mul_fermatQuotient hF b

theorem fermatQuotient_zero (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) : fermatQuotient hF (0 : MvPolynomial (Fin N) Λ) = 0 := by
  symm; apply eq_fermatQuotient_of_mul_eq hF
  simp [hp.out.ne_zero]

theorem fermatQuotient_natCast_self (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) :
    fermatQuotient hF (p : MvPolynomial (Fin N) Λ) = 1 - (p : MvPolynomial (Fin N) Λ) ^ (p - 1) := by
  symm; apply eq_fermatQuotient_of_mul_eq hF
  rw [map_natCast]
  have : (p : MvPolynomial (Fin N) Λ) ^ p =
      (p : MvPolynomial (Fin N) Λ) * (p : MvPolynomial (Fin N) Λ) ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.out.one_lt; omega
  rw [this]; ring

end

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [CharZero Λ] {p : ℕ} [hp : Fact p.Prime] {N : ℕ} {φ : Λ →+* Λ}
  (hF : ∀ x : Λ, (p : Λ) ∣ x ^ p - φ x) (Q : Ideal (MvPolynomial (Fin N) Λ))
  (hpQ : (p : MvPolynomial (Fin N) Λ) ∈ Q)
include hF hpQ

theorem expandMap_sub_pow_mem (a : MvPolynomial (Fin N) Λ) : expandMap (N := N) p φ a - a ^ p ∈ Q := by
  rw [← mul_fermatQuotient hF a]; exact Q.mul_mem_right _ hpQ

theorem expandMap_mem_of_mem {a : MvPolynomial (Fin N) Λ} (ha : a ∈ Q) : expandMap (N := N) p φ a ∈ Q := by
  have h1 := expandMap_sub_pow_mem hF Q hpQ a
  have h2 : a ^ p ∈ Q := Q.pow_mem_of_mem ha _ hp.out.pos
  simpa using Q.add_mem h1 h2

theorem fermatQuotient_add_sub_sub_mem {a : MvPolynomial (Fin N) Λ} (b : MvPolynomial (Fin N) Λ) (ha : a ∈ Q) :
    fermatQuotient hF (a + b) - fermatQuotient hF a - fermatQuotient hF b ∈ Q := by
  obtain ⟨r, hr⟩ := exists_fermatQuotient_add hF a b
  rw [hr, show fermatQuotient hF a + fermatQuotient hF b - a * b * r - fermatQuotient hF a - fermatQuotient hF b = -(a * (b * r)) by ring]
  exact Q.neg_mem (Q.mul_mem_right _ ha)

theorem fermatQuotient_mem_of_mem_sq {x : MvPolynomial (Fin N) Λ} (hx : x ∈ Q ^ 2) : fermatQuotient hF x ∈ Q := by
  rw [pow_two] at hx
  suffices h : x ∈ Q ∧ fermatQuotient hF x ∈ Q from h.2
  refine Submodule.mul_induction_on hx (fun m hm n hn => ⟨Q.mul_mem_right _ hm, ?_⟩)
    (fun x y hx hy => ⟨Q.add_mem hx.1 hy.1, ?_⟩)
  · rw [fermatQuotient_mul]
    exact Q.add_mem (Q.mul_mem_right _ (expandMap_mem_of_mem hF Q hpQ hm))
      (Q.mul_mem_right _ (Q.pow_mem_of_mem hn _ hp.out.pos))
  · have := fermatQuotient_add_sub_sub_mem hF Q hpQ y hx.1
    have h2 := Q.add_mem this (Q.add_mem hx.2 hy.2)
    simpa using h2

theorem fermatQuotient_mul_sub_pow_mul_mem (h : MvPolynomial (Fin N) Λ) {f : MvPolynomial (Fin N) Λ} (hf : f ∈ Q) :
    fermatQuotient hF (h * f) - h ^ p * fermatQuotient hF f ∈ Q := by
  rw [fermatQuotient_mul, show expandMap (N := N) p φ h * fermatQuotient hF f + f ^ p * fermatQuotient hF h - h ^ p * fermatQuotient hF f =
    (expandMap (N := N) p φ h - h ^ p) * fermatQuotient hF f + f ^ p * fermatQuotient hF h by ring]
  exact Q.add_mem (Q.mul_mem_right _ (expandMap_sub_pow_mem hF Q hpQ h))
    (Q.mul_mem_right _ (Q.pow_mem_of_mem hf _ hp.out.pos))

theorem fermatQuotient_mul_natCast_sub_mem (t : MvPolynomial (Fin N) Λ) :
    fermatQuotient hF (t * (p : MvPolynomial (Fin N) Λ)) - t ^ p * (1 - (p : MvPolynomial (Fin N) Λ) ^ (p - 1)) ∈ Q := by
  rw [fermatQuotient_mul, fermatQuotient_natCast_self, show expandMap (N := N) p φ t * (1 - (p : MvPolynomial (Fin N) Λ) ^ (p - 1)) +
      (p : MvPolynomial (Fin N) Λ) ^ p * fermatQuotient hF t - t ^ p * (1 - (p : MvPolynomial (Fin N) Λ) ^ (p - 1)) =
    (expandMap (N := N) p φ t - t ^ p) * (1 - (p : MvPolynomial (Fin N) Λ) ^ (p - 1)) +
      (p : MvPolynomial (Fin N) Λ) ^ p * fermatQuotient hF t by ring]
  exact Q.add_mem (Q.mul_mem_right _ (expandMap_sub_pow_mem hF Q hpQ t))
    (Q.mul_mem_right _ (Q.pow_mem_of_mem hpQ _ hp.out.pos))

theorem fermatQuotient_sum_mul_sub_sum_pow_mul_mem {c : ℕ} (l G : Fin c → MvPolynomial (Fin N) Λ) (hG : ∀ k, G k ∈ Q) (s : Finset (Fin c)) :
    fermatQuotient hF (∑ k ∈ s, l k * G k) - ∑ k ∈ s, l k ^ p * fermatQuotient hF (G k) ∈ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fermatQuotient_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := fermatQuotient_add_sub_sub_mem hF Q hpQ (∑ k ∈ s, l k * G k) (Q.mul_mem_left (l a) (hG a))
    have h2 := fermatQuotient_mul_sub_pow_mul_mem hF Q hpQ (l a) (hG a)
    have h3 := Q.add_mem (Q.add_mem h1 h2) ih
    convert h3 using 1
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.FrobeniusLiftMinors.FermatQuotient
