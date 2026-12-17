import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Smooth.IntegralClosure
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.GradingMap
open Polynomial TensorProduct

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.isIntegral_map_of_range {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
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

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap (A : Type*) [CommRing A] : A[X] →+* A[X][X] :=
  eval₂RingHom (C.comp C) (C X * X)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap_coeff {A : Type*} [CommRing A] (p : A[X]) (n : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap A p).coeff n = monomial n (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial e a =>
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap, coe_eval₂RingHom, eval₂_monomial, RingHom.comp_apply, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = e
    · subst h; simp [C_mul_X_pow_eq_monomial]
    · simp [h, Ne.symm h]

attribute [local instance] Polynomial.algebra in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.isIntegral_monomial_coeff {A : Type*} [CommRing A] (I : Ideal A) {c : A[X]}
    (hc : IsIntegral (reesAlgebra I) c) (n : ℕ) :
    IsIntegral (reesAlgebra I) (monomial n (c.coeff n)) := by
  have h : IsIntegral (Polynomial (reesAlgebra I)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap A c) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.isIntegral_map_of_range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap A) (fun r => ?_) hc
    have hl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap A (algebraMap (reesAlgebra I) A[X] r) ∈
        lifts (algebraMap (reesAlgebra I) A[X]) := by
      rw [lifts_iff_coeff_lifts]
      intro k
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap_coeff]
      have hr : (r : A[X]) ∈ reesAlgebra I := r.2
      rw [mem_reesAlgebra_iff] at hr
      exact ⟨⟨_, reesAlgebra.monomial_mem.mpr (hr k)⟩, rfl⟩
    obtain ⟨q, hq⟩ := (mem_lifts _).mp hl
    exact ⟨q, hq⟩
  have := (Polynomial.isIntegral_iff_isIntegral_coeff.mp h) n
  rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.gradingMap_coeff] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosureSmoothBaseChange.GradingMap
