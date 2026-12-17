import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PolynomialAlgebra
open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange

theorem isIntegral_of_map_mem_range {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra T U] (f : S →+* U)
    (hf : ∀ r : R, f (algebraMap R S r) ∈ (algebraMap T U).range) {a : S} (ha : IsIntegral R a) :
    IsIntegral T (f a) := by
  obtain ⟨p, hp, he⟩ := ha
  have hl : p.map (f.comp (algebraMap R S)) ∈ Polynomial.lifts (algebraMap T U) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    obtain ⟨t, ht⟩ := hf (p.coeff n)
    exact ⟨t, ht⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.hom_eval₂, he, map_zero]

noncomputable def coeffMonomialEmbedding (A : Type*) [CommRing A] : A[X] →+* A[X][X] :=
  eval₂RingHom (C.comp C) (C X * X)

theorem coeffMonomialEmbedding_coeff {A : Type*} [CommRing A] (p : A[X]) (n : ℕ) :
    (coeffMonomialEmbedding A p).coeff n = monomial n (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial e a =>
    simp only [coeffMonomialEmbedding, coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = e
    · subst h; simp [C_mul_X_pow_eq_monomial]
    · simp [h, Ne.symm h]

attribute [local instance] Polynomial.algebra in
theorem monomial_coeff_isIntegral {A : Type*} [CommRing A] (I : Ideal A) {c : A[X]}
    (hc : IsIntegral (reesAlgebra I) c) (n : ℕ) :
    IsIntegral (reesAlgebra I) (monomial n (c.coeff n)) := by
  have h : IsIntegral (Polynomial (reesAlgebra I)) (coeffMonomialEmbedding A c) := by
    refine isIntegral_of_map_mem_range (coeffMonomialEmbedding A) (fun r => ?_) hc
    have hl : coeffMonomialEmbedding A (algebraMap (reesAlgebra I) A[X] r) ∈
        lifts (algebraMap (reesAlgebra I) A[X]) := by
      rw [lifts_iff_coeff_lifts]
      intro k
      rw [coeffMonomialEmbedding_coeff]
      have hr : (r : A[X]) ∈ reesAlgebra I := r.2
      rw [mem_reesAlgebra_iff] at hr
      exact ⟨⟨_, reesAlgebra.monomial_mem.mpr (hr k)⟩, rfl⟩
    obtain ⟨q, hq⟩ := (mem_lifts _).mp hl
    exact ⟨q, hq⟩
  have := (Polynomial.isIntegral_iff_isIntegral_coeff.mp h) n
  rwa [coeffMonomialEmbedding_coeff] at this

end Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
