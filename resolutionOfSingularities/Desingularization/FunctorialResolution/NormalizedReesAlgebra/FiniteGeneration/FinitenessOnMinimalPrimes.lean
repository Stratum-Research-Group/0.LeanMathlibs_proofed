import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.FinitenessOnMinimalPrimes
universe u

section

open Polynomial
open scoped nonZeroDivisors

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.finite_on_minimalPrime (k : Type u) [Field k] [PerfectField k] {A : Type u} [CommRing A] [IsReduced A]
    [Finite (minimalPrimes A)] [Algebra k A] [Algebra.FiniteType k A] {r : ℕ}
    (N : ℕ × ℕ → Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hQ : ∀ ν, (Q.piece ν : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) = {x | _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (N ν) x})
    (R : Subalgebra A (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ))) (hRfg : R.FG) (hRmem : ∀ ν, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.LiesInDegree R (N ν) ν)
    (P : minimalPrimes A)
    (hcase : (∀ D : Fin r, ∃ g ∈ N (1, 0), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * g ∈ N (1, 0)) ∨
      ∃ m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r, ∀ ν, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (N ν) (m ^ (ν.1 + ν.2))) :
    ∃ (n : ℕ) (e : Fin n → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r), ∀ z ∈ Q.bigradedAlgebra, ∃ c : Fin n → R,
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r z = ∑ i, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (c i : AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ)) * e i := by
  classical
  let ψR : R →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r).comp R.val.toRingHom
  let B : Subring (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) := ψR.range
  let ρ : R →+* B := ψR.rangeRestrict
  have hρ : Function.Surjective ρ := RingHom.rangeRestrict_surjective _
  letI : Algebra k R := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType A R := (Subalgebra.fg_iff_finiteType R).1 hRfg
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  letI : Algebra k B := (ρ.comp (algebraMap k R)).toAlgebra
  let ρa : R →ₐ[k] B := { ρ with commutes' := fun _ => rfl }
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective ρa hρ
  haveI hfin := _root_.Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_isDomain k B
  obtain ⟨n, s, hs⟩ := @Module.Finite.exists_fin _ _ _ _ _ hfin
  letI : Algebra B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) := B.subtype.toAlgebra
  have hinjB : Function.Injective B.subtype := Subtype.val_injective
  let j : FractionRing B →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r := IsFractionRing.lift hinjB
  have hj : ∀ b : B, j (algebraMap B (FractionRing B) b) = b := IsFractionRing.lift_algebraMap hinjB
  let jA : FractionRing B →ₐ[B] _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r := { j with commutes' := hj }
  have hψ : (algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r)).comp ρ =
      (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r).comp (algebraMap R (AddMonoidAlgebra (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (ℕ × ℕ))) := RingHom.ext fun _ => rfl
  let F : Subfield (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) := j.fieldRange
  have hRF : ∀ z ∈ R, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r z ∈ F := fun z hz =>
    ⟨algebraMap B (FractionRing B) (ρ ⟨z, hz⟩), by rw [hj]; rfl⟩
  have hAF : ∀ a : A, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap A _ a)) ∈ F := by
    intro a
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_zero, ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.algebraMap_eq_bigradedMonomial_zero]
    exact hRF _ (R.algebraMap_mem a)
  have hgood : (∀ D : Fin r, ∃ g ∈ N (1, 0), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * g ∈ N (1, 0)) →
      ∀ x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x) ∈ F := by
    intro hG
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded_mem_of_generators_mem F hAF fun D => ?_
    obtain ⟨g, hg, hg0, hμg⟩ := hG D
    have e : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (1, 0) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * g)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (1, 0) g) := by
      rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_zero, ← map_mul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedMonomial_mul, zero_add]
    have hne := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_ne_zero (1, 0) hg0
    have : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (1, 0) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D * g)) / _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial (1, 0) g) := by
      rw [e, mul_div_cancel_right₀ _ hne]
    rw [this]
    exact F.div_mem (hRF _ (hRmem _ _ hμg)) (hRF _ (hRmem _ _ hg))
  have hgen : ∀ (ν : ℕ × ℕ) (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule (N ν) y → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y) ∈ F := by
    intro ν y hy'
    by_cases hJP : ∃ g ∈ N ν, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g ≠ 0
    · obtain ⟨g, hgN, hg0⟩ := hJP
      have hκg : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g) ≠ 0 := (map_ne_zero (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r)).2 hg0
      have hθy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r y) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν g) / _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g) := by
        rw [eq_div_iff hκg, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_mul_eq]
      rcases hcase with hG | ⟨m, hm⟩
      · rw [hθy]
        exact F.div_mem (F.mul_mem (hgood hG y) (hRF _ (hRmem ν g hgN))) (hgood hG g)
      · obtain ⟨c, hc⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_const_of_constantMultiples (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_pow (hm ν)) hgN hg0 hy'
        have : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants P r c) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν g) := by
          rw [hθy, hc, RingHom.map_mul, mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g)), ← mul_assoc,
            mul_div_assoc, div_self hκg, mul_one]
        rw [this]
        exact F.mul_mem (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded_componentConstants_mem F hAF c) (hRF _ (hRmem ν g hgN))
    · push Not at hJP
      rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_eq_zero_of_vanishes (P := P) hJP hy', AddMonoidAlgebra.single_zero, map_zero]
      exact F.zero_mem
  have key : ∀ z ∈ Q.bigradedAlgebra, ∃ w ∈ integralClosure B (FractionRing B), j w = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ν, y, hy, rfl⟩ := hx
      have hy' : y ∈ (Q.piece ν : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) := hy
      rw [hQ ν] at hy'
      obtain ⟨w, hw⟩ := RingHom.mem_fieldRange.1 (hgen ν y hy')
      refine ⟨w, ?_, hw⟩
      have hintR : IsIntegral R (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.isIntegral_monomial_of_integralOverSubmodule R (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.liesInDegree_pow (hRmem ν)) hy'
      have hintE : IsIntegral B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν y)) := IsIntegral.map_of_comp_eq ρ _ hψ hintR
      rw [← hw] at hintE
      exact (isIntegral_algHom_iff jA jA.toRingHom.injective).1 hintE
    | algebraMap a =>
      refine ⟨algebraMap B (FractionRing B) (ρ (algebraMap A R a)), Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [hj]; rfl
    | add x y _ _ hx hy =>
      obtain ⟨w₁, hw₁, e₁⟩ := hx
      obtain ⟨w₂, hw₂, e₂⟩ := hy
      exact ⟨w₁ + w₂, Subalgebra.add_mem _ hw₁ hw₂, by rw [map_add, map_add, e₁, e₂]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w₁, hw₁, e₁⟩ := hx
      obtain ⟨w₂, hw₂, e₂⟩ := hy
      exact ⟨w₁ * w₂, Subalgebra.mul_mem _ hw₁ hw₂, by rw [map_mul, map_mul, e₁, e₂]⟩
  refine ⟨n, fun i => j (s i), ?_⟩
  intro z hz
  obtain ⟨w, hw, hwz⟩ := key z hz
  have hmem : (⟨w, hw⟩ : integralClosure B (FractionRing B)) ∈ Submodule.span B (Set.range s) := by
    rw [hs]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hmem
  choose r' hr using fun i => hρ (c i)
  refine ⟨r', ?_⟩
  have e1 : w = ∑ i, algebraMap B (FractionRing B) (c i) * (s i : FractionRing B) := by
    have := congrArg Subtype.val hc
    simpa [Algebra.smul_def] using this.symm
  rw [← hwz, e1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hj, ← hr i]
  rfl

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.FinitenessOnMinimalPrimes
