import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GradedQuotientIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization

open Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ} (g : Fin n → B)

def consOne : Fin (n + 1) → B := Fin.cons (1 : B) g

noncomputable def aevalConsOneMulX : MvPolynomial (Fin (n + 1)) A →ₐ[A] B[X] :=
  MvPolynomial.aeval (fun i => C (consOne g i) * X)

noncomputable def aevalConsOne : MvPolynomial (Fin (n + 1)) A →ₐ[A] B :=
  MvPolynomial.aeval (consOne g)

theorem aevalConsOneMulX_monomial (d : Fin (n + 1) →₀ ℕ) (a : A) :
    aevalConsOneMulX g (MvPolynomial.monomial d a) = C (aevalConsOne g (MvPolynomial.monomial d a)) * X ^ d.degree := by
  simp only [aevalConsOneMulX, aevalConsOne, MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply]
  rw [mul_assoc]
  rfl

theorem aevalConsOneMulX_of_isHomogeneous {q : MvPolynomial (Fin (n + 1)) A} {k : ℕ} (hq : q.IsHomogeneous k) :
    aevalConsOneMulX g q = C (aevalConsOne g q) * X ^ k := by
  classical
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aevalConsOneMulX_monomial]
  have h := hq (MvPolynomial.mem_support_iff.mp hd)
  rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, h]

theorem coeff_aevalConsOneMulX (f : MvPolynomial (Fin (n + 1)) A) (j : ℕ) :
    (aevalConsOneMulX g f).coeff j = aevalConsOne g (MvPolynomial.homogeneousComponent j f) := by
  classical
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [aevalConsOneMulX_of_isHomogeneous g (MvPolynomial.homogeneousComponent_isHomogeneous _ _), Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem ker_aevalConsOneMulX_isHomogeneous :
    (RingHom.ker (aevalConsOneMulX (A := A) g).toRingHom).IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) := by
  intro k f hf
  have e : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A) f k :
      MvPolynomial (Fin (n + 1)) A) = MvPolynomial.homogeneousComponent k f :=
    MvPolynomial.decomposition.decompose'_apply f k
  rw [e, RingHom.mem_ker]
  rw [RingHom.mem_ker] at hf
  change aevalConsOneMulX g _ = 0
  change aevalConsOneMulX g f = 0 at hf
  rw [aevalConsOneMulX_of_isHomogeneous g (MvPolynomial.homogeneousComponent_isHomogeneous k f), ← coeff_aevalConsOneMulX, hf,
    Polynomial.coeff_zero, map_zero, zero_mul]

theorem ker_rangeRestrict_aevalConsOneMulX :
    RingHom.ker (aevalConsOneMulX (A := A) g).rangeRestrict.toRingHom = RingHom.ker (aevalConsOneMulX (A := A) g).toRingHom := by
  ext f
  simp only [RingHom.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem X_mem_range_aevalConsOneMulX : (X : B[X]) ∈ (aevalConsOneMulX (A := A) g).range :=
  ⟨MvPolynomial.X 0, by simp [aevalConsOneMulX, consOne]⟩

theorem C_mul_X_mem_range_aevalConsOneMulX (i : Fin n) : C (g i) * X ∈ (aevalConsOneMulX (A := A) g).range :=
  ⟨MvPolynomial.X i.succ, by simp [aevalConsOneMulX, consOne]⟩

theorem C_algebraMap_mem_range_aevalConsOneMulX (a : A) : C (algebraMap A B a) ∈ (aevalConsOneMulX (A := A) g).range :=
  ⟨MvPolynomial.C a, by simp [aevalConsOneMulX, Polynomial.algebraMap_apply]⟩

theorem C_mul_X_pow_mem_range_of_le {b : B} {e e' : ℕ} (h : C b * X ^ e ∈ (aevalConsOneMulX (A := A) g).range) (hle : e ≤ e') :
    C b * X ^ e' ∈ (aevalConsOneMulX (A := A) g).range := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add, ← mul_assoc]
  exact mul_mem h (pow_mem (X_mem_range_aevalConsOneMulX (A := A) g) k)

theorem exists_C_mul_X_pow_mem_range (f : MvPolynomial (Fin n) A →ₐ[A] B) (hg : ∀ i, f (MvPolynomial.X i) = g i)
    (q : MvPolynomial (Fin n) A) : ∃ e : ℕ, C (f q) * X ^ e ∈ (aevalConsOneMulX (A := A) g).range := by
  refine MvPolynomial.induction_on
    (motive := fun q => ∃ e : ℕ, C (f q) * X ^ e ∈ (aevalConsOneMulX (A := A) g).range) q ?_ ?_ ?_
  · intro a
    exact ⟨0, by simpa using C_algebraMap_mem_range_aevalConsOneMulX g a⟩
  · rintro p q ⟨e1, h1⟩ ⟨e2, h2⟩
    refine ⟨e1 + e2, ?_⟩
    have : C (f (p + q)) * X ^ (e1 + e2) = (C (f p) * X ^ e1) * X ^ e2 + (C (f q) * X ^ e2) * X ^ e1 := by
      rw [map_add, map_add, pow_add]; ring
    rw [this]
    exact add_mem (mul_mem h1 (pow_mem (X_mem_range_aevalConsOneMulX (A := A) g) _)) (mul_mem h2 (pow_mem (X_mem_range_aevalConsOneMulX (A := A) g) _))
  · rintro p i ⟨e, h⟩
    refine ⟨e + 1, ?_⟩
    have : C (f (p * MvPolynomial.X i)) * X ^ (e + 1) = (C (f p) * X ^ e) * (C (g i) * X) := by
      rw [map_mul, hg, map_mul, pow_succ]; ring
    rw [this]
    exact mul_mem h (C_mul_X_mem_range_aevalConsOneMulX (A := A) g i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization
