import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ReesPieces
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
universe u

section

open Polynomial
open scoped nonZeroDivisors

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

section

variable {A : Type u} [CommRing A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedFactor_fg [IsNoetherianRing A] (𝔞 𝔡 : Ideal A) (d : ℕ) (D : Fin r) : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 𝔡 d D).FG := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
  simp only [Submodule.add_eq_sup]
  exact (((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg _).sup ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg _).mul (Submodule.fg_span_singleton _))).sup
    ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg _).mul (Submodule.fg_span_singleton _))).sup
      ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg _).mul (Submodule.fg_span_singleton _))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedCenter_fg [IsNoetherianRing A] (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) :
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d).FG :=
  (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ofIdeal_fg 𝔠).mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.fg_finsetProd _ _ fun D _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.weightedFactor_fg 𝔞 (𝔡 D) d D)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal {K : Type u} [CommRing K] [Algebra A K] {I : Ideal A} {a : A} (ha : a ∈ I) :
    algebraMap A K a ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := K) I :=
  Submodule.mem_map_of_mem ha

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor {𝔞 𝔡 : Ideal A} {d : ℕ} {D : Fin r} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ (2 * d))) :
    x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 𝔡 d D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor; simp only [Submodule.add_eq_sup]
  exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mul_variable_mem_weightedFactor {𝔞 𝔡 : Ideal A} {d : ℕ} {D : Fin r} {x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (𝔞 ^ (2 * d))) :
    x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor 𝔞 𝔡 d D := by
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor; simp only [Submodule.add_eq_sup]
  exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Submodule.mul_mem_mul hx (Submodule.mem_span_singleton_self _))))

variable [IsReduced A] [Finite (minimalPrimes A)]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_ne_zero (P : minimalPrimes A) {c : A} (hc : c ∉ (P : Ideal A)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c) ≠ 0 := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base]
  intro h
  exact hc ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_componentFractionField_eq_zero_iff P c).1 (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants_injective P r (h.trans (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants P r).map_zero.symm)))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_mem_weightedCenter_of_not_mem (P : minimalPrimes A) (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) {c a0 : A}
    (hc : c ∈ 𝔠) (hcP : c ∉ (P : Ideal A)) (ha0 : a0 ∈ 𝔞 ^ (2 * d)) (ha0P : a0 ∉ (P : Ideal A)) (D : Fin r) :
    ∃ g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * g ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d := by
  classical
  let x : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := fun E =>
    if E = D then algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a0 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D else algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a0
  refine ⟨algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * ∏ _E : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a0, ?_, ?_, ?_⟩
  · exact Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal hc)
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule _ _ _ fun E _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal ha0))
  · rw [map_mul, map_prod]
    exact mul_ne_zero (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_ne_zero P hcP) (Finset.prod_ne_zero_iff.2 fun E _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_ne_zero P ha0P)
  · have e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * ∏ _E : Fin r, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a0) =
        algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) c * ∏ E, x E := by
      rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ D),
        ← Finset.mul_prod_erase Finset.univ (fun _ => algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a0) (Finset.mem_univ D)]
      have : ∏ E ∈ Finset.univ.erase D, x E = ∏ E ∈ Finset.univ.erase D, algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) a0 :=
        Finset.prod_congr rfl fun E hE => if_neg (Finset.ne_of_mem_erase hE)
      rw [this]
      simp only [x, if_pos rfl]
      ring
    rw [e]
    refine Submodule.mul_mem_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal hc) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.prod_mem_prod_submodule _ _ _ fun E _ => ?_)
    by_cases h : E = D
    · subst h; simp only [x, if_pos rfl]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mul_variable_mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal ha0)
    · simp only [x, if_neg h]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.mem_weightedFactor (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_mem_ofIdeal ha0)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_weightedCenter_of_le (P : minimalPrimes A) (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (h2d : 𝔞 ^ (2 * d) ≤ P) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d) (1 * ∏ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 4)) := by
  have hd : 𝔞 ^ d ≤ P := by
    intro x hx
    have : x * x ∈ 𝔞 ^ (2 * d) := by rw [two_mul, pow_add]; exact Ideal.mul_mem_mul hx hx
    rcases (inferInstance : (P : Ideal A).IsPrime).mem_or_mem (h2d this) with h | h <;> exact h
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_ofIdeal P 𝔠) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_prod _ _ _ fun D _ => ?_)
  unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialFactor
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_add (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_add (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_add (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_of_vanishesOnComponent (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_ofIdeal h2d) _)
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_of_vanishesOnComponent (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_mul_right (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_ofIdeal h2d) _) _))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_of_vanishesOnComponent (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_mul_right (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_ofIdeal (Ideal.mul_le_left.trans hd)) _) _)) ?_
  have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_ofIdeal P (𝔡 D ^ 2)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_span P (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D ^ 4))
  rwa [one_mul] at this

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_reesPiece {P : minimalPrimes A} {𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (IS : Ideal A) {m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r} (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P 𝔈 m)
    (ν : ℕ × ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.reesPiece 𝔈 IS ν) (m ^ (ν.1 + ν.2)) := by
  have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_pow h (ν.1 + ν.2)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_pow (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_ofIdeal P IS) ν.2)
  rw [one_pow, mul_one] at this
  exact this

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.pi_single_sum (R : Subalgebra A (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ))) [DecidableEq (minimalPrimes A)]
    (P : minimalPrimes A) {n : ℕ} (c : Fin n → R) (e : Fin n → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) :
    letI : Algebra R ((Q : minimalPrimes A) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField Q r) :=
      ((RingHom.pi fun Q => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField Q r).comp R.val.toRingHom).toAlgebra
    Pi.single P (∑ i, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (c i : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) * e i) =
      ∑ i, c i • (Pi.single P (e i) : (Q : minimalPrimes A) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField Q r) := by
  letI : Algebra R ((Q : minimalPrimes A) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField Q r) :=
    ((RingHom.pi fun Q => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField Q r).comp R.val.toRingHom).toAlgebra
  funext Q
  simp only [Finset.sum_apply, Algebra.smul_def, Pi.mul_apply, RingHom.algebraMap_toAlgebra,
    RingHom.comp_apply, RingHom.pi_apply]
  by_cases h : Q = P
  · subst h; simp
  · simp [h]

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.WeightedCentres
