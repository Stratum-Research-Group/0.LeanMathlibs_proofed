import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples
universe u

section

open Polynomial
open scoped nonZeroDivisors

attribute [local instance] _root_.Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

section

variable {A : Type u} [CommRing A] [IsReduced A] [Finite (minimalPrimes A)] {r : ℕ} (P : minimalPrimes A)

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples (X : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) : Prop := ∀ a ∈ X, ∃ c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r a = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants P r c * m

def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent (X : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Prop := ∀ a ∈ X, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r a = 0

variable {P}

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_mul {X Y : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} {m m' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r} (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P X m) (hY : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P Y m') :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (X * Y) (m * m') := by
  intro h hh
  refine Submodule.mul_induction_on hh (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · obtain ⟨c, hc⟩ := hX a ha
    obtain ⟨c', hc'⟩ := hY b hb
    exact ⟨c * c', by rw [map_mul, hc, hc', map_mul]; ring⟩
  · obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [RingHom.map_add, hc, hc', RingHom.map_add]; ring⟩

variable (P) in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_one : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (1 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) 1 := by
  intro h hh
  obtain ⟨a, rfl⟩ := Submodule.mem_one.1 hh
  exact ⟨algebraMap A _ a, by rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base, mul_one]⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_pow {X : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} {m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r} (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P X m) : ∀ j : ℕ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (X ^ j) (m ^ j)
  | 0 => by rw [pow_zero, pow_zero]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_one P
  | j + 1 => by rw [pow_succ, pow_succ]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_mul (constantMultiples_pow hX j) hX

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_add {X Y : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} {m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r} (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P X m) (hY : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P Y m) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (X + Y) m := by
  intro h hh
  rw [Submodule.add_eq_sup] at hh
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hh
  obtain ⟨c, hc⟩ := hX a ha
  obtain ⟨c', hc'⟩ := hY b hb
  exact ⟨c + c', by rw [RingHom.map_add, hc, hc', RingHom.map_add]; ring⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_of_vanishesOnComponent {X : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P X) (m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P X m :=
  fun a ha => ⟨0, by rw [hX a ha, map_zero, zero_mul]⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_mul_right {X : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P X) (Y : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P (X * Y) := by
  intro h hh
  refine Submodule.mul_induction_on hh (fun a ha b _ => ?_) (fun x y hx hy => ?_)
  · rw [map_mul, hX a ha, zero_mul]
  · rw [RingHom.map_add, hx, hy, add_zero]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_mul_left (X : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) {Y : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hY : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P Y) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P (X * Y) := by
  rw [mul_comm]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_mul_right hY X

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_ofIdeal {I : Ideal A} (hI : I ≤ P) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) I) := by
  intro h hh
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 hh
  show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap A _ a) = 0
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.algebraMap_componentFractionField_eq_zero_iff P a).2 (hI ha), map_zero]

variable (P) in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_ofIdeal (I : Ideal A) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) I) 1 := by
  intro h hh
  obtain ⟨a, _, rfl⟩ := Submodule.mem_map.1 hh
  exact ⟨algebraMap A _ a, by show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap A _ a) = _; rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base, mul_one]⟩

variable (P) in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_span (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (Submodule.span A {x}) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x) := by
  intro h hh
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hh
  exact ⟨algebraMap A _ a, by rw [Algebra.smul_def, map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base]⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_prod {ι : Type*} (s : Finset ι) (X : ι → Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (m : ι → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r)
    (h : ∀ i ∈ s, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (X i) (m i)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (∏ i ∈ s, X i) (∏ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_one P
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.constantMultiples_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_pow_succ {X : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hX : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P X) (j : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P (X ^ (j + 1)) := by
  rw [pow_succ]; exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_mul_left _ hX

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_const_of_constantMultiples {N : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} {m : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r} (hN : ∀ j, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples P (N ^ j) (m ^ j)) {g y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hg : g ∈ N) (hg0 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g ≠ 0) (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N y) : ∃ c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r y = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants P r c * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g := by
  classical
  obtain ⟨c0, hc0⟩ := hN 1 g (by rwa [pow_one])
  rw [pow_one] at hc0
  have hm : m ≠ 0 := by rintro rfl; rw [mul_zero] at hc0; exact hg0 hc0
  obtain ⟨n, a, ha, heq⟩ := hy
  choose c hc using fun i => hN (i + 1) (a (i + 1)) (ha (i + 1))
  have hyz : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r y = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r y / m * m := by rw [div_mul_cancel₀ _ hm]
  set z := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r y / m with hzdef
  have hz : z ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
      algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) (MvPolynomial.C (c i)) * z ^ (n - i) = 0 := by
    have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r) heq
    rw [RingHom.map_add, RingHom.map_finsetSum, map_pow, map_zero] at h1
    have hmn : m ^ (n + 1) ≠ 0 := pow_ne_zero _ hm
    have e : m ^ (n + 1) * (z ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
        algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) (MvPolynomial.C (c i)) * z ^ (n - i)) = 0 := by
      rw [mul_add, Finset.mul_sum]
      have e1 : m ^ (n + 1) * z ^ (n + 1) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r y ^ (n + 1) := by
        rw [hyz, mul_pow, mul_comm]
      have e2 : ∀ i ∈ Finset.range (n + 1), m ^ (n + 1) *
          (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentPolynomials P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) (MvPolynomial.C (c i)) * z ^ (n - i)) =
          _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (a (i + 1) * y ^ (n - i)) := by
        intro i hi
        have hi' : n + 1 = (i + 1) + (n - i) := by have := Finset.mem_range.1 hi; omega
        rw [map_mul, map_pow, hc i, hyz, hi', pow_add, mul_pow]
        simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants, RingHom.comp_apply]
        ring
      rw [e1, Finset.sum_congr rfl e2]
      exact h1
    exact (mul_eq_zero.1 e).resolve_left hmn
  obtain ⟨e, he⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.exists_const_of_integral_over_constants z n c hz
  have hc0' : c0 ≠ 0 := by rintro rfl; rw [map_zero, zero_mul] at hc0; exact hg0 hc0
  refine ⟨e / c0, ?_⟩
  rw [hc0, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hc0', hyz, he]
  rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_eq_zero_of_vanishes {N : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hZ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.VanishesOnComponent P N) {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule N y) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r y = 0 := by
  obtain ⟨n', a, ha, heq⟩ := hy
  have h0 : ∀ i ∈ Finset.range (n' + 1), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (a (i + 1) * y ^ (n' - i)) = 0 := by
    intro i _; rw [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.vanishesOnComponent_pow_succ hZ i _ (ha (i + 1)), zero_mul]
  have h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (y ^ (n' + 1) + ∑ i ∈ Finset.range (n' + 1), a (i + 1) * y ^ (n' - i)) = 0 := by
    rw [heq, map_zero]
  rw [RingHom.map_add, RingHom.map_finsetSum, Finset.sum_eq_zero h0, add_zero, map_pow] at h1
  exact (pow_eq_zero_iff (Nat.succ_ne_zero n')).1 h1

end

section

variable {A : Type u} [CommRing A] [IsReduced A] [Finite (minimalPrimes A)] {r : ℕ} {P : minimalPrimes A}

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded (P : minimalPrimes A) (r : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r :=
  (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r)).comp (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_zero (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial 0 x) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial]
  show _ = algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r) (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedRationalFunctions P r) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x))
  rw [AddMonoidAlgebra.coe_algebraMap]; rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_mul_eq (ν : ℕ × ℕ) (x g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν g) := by
  rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_zero, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_zero, ← map_mul, ← map_mul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedMonomial_mul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.bigradedMonomial_mul, zero_add,
    add_zero, mul_comm]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial_ne_zero (ν : ℕ × ℕ) {g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hg : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r g ≠ 0) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField P r (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν g) ≠ 0 := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toBigradedFractionField_monomial]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
  rwa [Ne, AddMonoidAlgebra.single_eq_zero]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded_componentConstants_mem (F : Subfield (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r)) (hAF : ∀ a : A, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap A _ a)) ∈ F)
    (c : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.componentConstants P r c) ∈ F := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ (P : Ideal A)) c
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  have e : ∀ a'' : A, algebraMap (A ⧸ (P : Ideal A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P) (Ideal.Quotient.mk _ a'') =
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P) a'' := fun a'' => by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ (P : Ideal A)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ComponentFractionField P)]; rfl
  rw [map_div₀, map_div₀, e, e, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base, ← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions_algebraMap_base]
  exact F.div_mem (hAF a') (hAF b')

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded_mem_of_generators_mem (F : Subfield (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.BigradedFractionField P r)) (hAF : ∀ a : A, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap A _ a)) ∈ F)
    (hμ : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.monomialVariable D)) ∈ F) (x : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x) ∈ F := by
  have hpoly : ∀ f : MvPolynomial (Fin r) A, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f)) ∈ F := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact hAF a
    | add p q hp hq => rw [RingHom.map_add, RingHom.map_add, RingHom.map_add]; exact F.add_mem hp hq
    | mul_X p D hp => rw [map_mul, map_mul, RingHom.map_mul]; exact F.mul_mem hp (hμ D)
  obtain ⟨⟨f, s⟩, hs⟩ := IsLocalization.surj (MvPolynomial (Fin r) A)⁰ x
  have hsne : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s : MvPolynomial (Fin r) A))) ≠ 0 :=
    ((IsLocalization.map_units (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s).map ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r))).ne_zero
  have : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r x) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) f)) /
      _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.rationalFunctionsToBigraded P r (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.toComponentRationalFunctions P r (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (s : MvPolynomial (Fin r) A))) := by
    rw [eq_div_iff hsne, ← RingHom.map_mul, ← map_mul, hs]
  rw [this]
  exact F.div_mem (hpoly f) (hpoly s)

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGeneration.ConstantMultiples
