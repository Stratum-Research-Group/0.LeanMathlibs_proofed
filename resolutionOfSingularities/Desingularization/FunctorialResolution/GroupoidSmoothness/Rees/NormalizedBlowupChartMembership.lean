import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IntegralityUnderBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Polynomial TensorProduct
open scoped nonZeroDivisors

lemma exists_integral_equation_of_isIntegral {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {y : S} (h : IsIntegral R y) :
    ∃ (n : ℕ) (c : ℕ → R),
      y ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap R S (c (i + 1)) * y ^ (n - i) = 0 := by
  obtain ⟨p, hp, hpy⟩ := h
  by_cases hd : p.natDegree = 0
  · have h1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd
    rw [h1, Polynomial.eval₂_one] at hpy
    haveI : Subsingleton S := subsingleton_of_zero_eq_one hpy.symm
    exact ⟨0, fun _ => 0, Subsingleton.elim _ _⟩
  · obtain ⟨n, hn⟩ : ∃ n, p.natDegree = n + 1 := ⟨p.natDegree - 1, by omega⟩
    refine ⟨n, fun j => p.coeff (n + 1 - j), ?_⟩
    rw [Polynomial.eval₂_eq_sum_range, hn, Finset.sum_range_succ] at hpy
    have hlead : p.coeff (n + 1) = 1 := by rw [← hn]; exact hp.coeff_natDegree
    rw [hlead, map_one, one_mul] at hpy
    have key : ∑ i ∈ Finset.range (n + 1), algebraMap R S (p.coeff (n + 1 - (i + 1))) * y ^ (n - i)
        = ∑ i ∈ Finset.range (n + 1), algebraMap R S (p.coeff i) * y ^ i := by
      calc ∑ i ∈ Finset.range (n + 1), algebraMap R S (p.coeff (n + 1 - (i + 1))) * y ^ (n - i)
          = ∑ j ∈ Finset.range (n + 1), (fun i => algebraMap R S (p.coeff i) * y ^ i) (n + 1 - 1 - j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' := Finset.mem_range.mp hj
            simp only []
            rw [show n + 1 - (j + 1) = n + 1 - 1 - j by omega, show n - j = n + 1 - 1 - j by omega]
        _ = ∑ j ∈ Finset.range (n + 1), (fun i => algebraMap R S (p.coeff i) * y ^ i) j :=
            Finset.sum_range_reflect (fun i => algebraMap R S (p.coeff i) * y ^ i) (n + 1)
    beta_reduce
    rw [add_comm, key]
    exact hpy

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma algebraMap_mul_invSelf_eq_one (f : A) : algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) = 1 := by
  exact IsLocalization.Away.mul_invSelf (algebraMap A K f)

lemma algebraMap_away_eq_algebraMap_algebraMap (f a : A) : algebraMap A (Localization.Away (algebraMap A K f)) a = algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K a) := by
  exact IsScalarTower.algebraMap_apply A K _ a

lemma algebraMap_mul_invSelf_pow_shift (f β : A) (e m : ℕ) :
    algebraMap A (Localization.Away (algebraMap A K f)) β * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ e = algebraMap A (Localization.Away (algebraMap A K f)) (β * f ^ m) * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (e + m) := by
  have h1 : algebraMap A (Localization.Away (algebraMap A K f)) f *
      (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) = 1 := by
    rw [algebraMap_away_eq_algebraMap_algebraMap (K := K)]
    exact algebraMap_mul_invSelf_eq_one f
  set t := (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) with ht
  rw [map_mul, map_pow, pow_add]
  calc algebraMap A _ β * t ^ e = algebraMap A _ β * t ^ e * (algebraMap A _ f * t) ^ m := by
        rw [h1, one_pow, mul_one]
    _ = _ := by ring

lemma exists_pow_repr_of_mem_adjoin (I : Ideal A) (f : A) {r : (Localization.Away (algebraMap A K f))} (hr : r ∈ (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)})) :
    ∃ (e : ℕ) (β : A), β ∈ (I ⊔ Ideal.span {f}) ^ e ∧ r = algebraMap A (Localization.Away (algebraMap A K f)) β * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ e := by
  have hfJ : f ∈ I ⊔ Ideal.span {f} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨1, g, by rw [pow_one]; exact Ideal.mem_sup_left hg, by rw [pow_one]⟩
  | algebraMap a =>
    exact ⟨0, a, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, by rw [pow_zero, mul_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, β1, hβ1, rfl⟩ := hx
    obtain ⟨e2, β2, hβ2, rfl⟩ := hy
    refine ⟨e1 + e2, β1 * f ^ e2 + β2 * f ^ e1, ?_, ?_⟩
    · rw [pow_add]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul hβ1 (Ideal.pow_mem_pow hfJ _)) ?_
      rw [mul_comm (_ ^ e1)]
      exact Ideal.mul_mem_mul hβ2 (Ideal.pow_mem_pow hfJ _)
    · rw [algebraMap_mul_invSelf_pow_shift (K := K) f β1 e1 e2,
        algebraMap_mul_invSelf_pow_shift (K := K) f β2 e2 e1, add_comm e2 e1, map_add, add_mul]
  | mul x y _ _ hx hy =>
    obtain ⟨e1, β1, hβ1, rfl⟩ := hx
    obtain ⟨e2, β2, hβ2, rfl⟩ := hy
    refine ⟨e1 + e2, β1 * β2, ?_, ?_⟩
    · rw [pow_add]; exact Ideal.mul_mem_mul hβ1 hβ2
    · rw [map_mul, pow_add]; ring

lemma algebraMap_mul_invSelf_pow_mem_adjoin (I : Ideal A) (f : A) :
    ∀ (e : ℕ) (β : A), β ∈ (I ⊔ Ideal.span {f}) ^ e → algebraMap A (Localization.Away (algebraMap A K f)) β * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ e ∈ (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) := by
  have hfu : algebraMap A (Localization.Away (algebraMap A K f)) f * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) = 1 := by
    rw [algebraMap_away_eq_algebraMap_algebraMap (K := K) f f]
    exact algebraMap_mul_invSelf_eq_one f
  intro e
  induction e with
  | zero =>
    intro β _
    rw [pow_zero, mul_one]
    exact Subalgebra.algebraMap_mem _ β
  | succ e ih =>
    intro β hβ
    rw [pow_succ] at hβ
    refine Submodule.mul_induction_on (C := fun β => algebraMap A (Localization.Away (algebraMap A K f)) β * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (e + 1) ∈ (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)})) hβ ?_ ?_
    · intro a ha b hb
      obtain ⟨g, hg, y, hy, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      have h1 : algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f) ∈ Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)} :=
        Algebra.subset_adjoin ⟨g, hg, rfl⟩
      have h2 : algebraMap A (Localization.Away (algebraMap A K f)) (a * (g + r * f)) * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (e + 1) = (algebraMap A (Localization.Away (algebraMap A K f)) a * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ e) * (algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f) + algebraMap A (Localization.Away (algebraMap A K f)) r * (algebraMap A (Localization.Away (algebraMap A K f)) f * IsLocalization.Away.invSelf (algebraMap A K f))) := by
        simp only [map_mul, map_add, pow_succ]; ring
      show _ ∈ _
      rw [h2, hfu, mul_one]
      exact Subalgebra.mul_mem _ (ih a ha) (Subalgebra.add_mem _ h1 (Subalgebra.algebraMap_mem _ r))
    · intro x y hx hy
      show _ ∈ _
      rw [map_add, add_mul]
      exact Subalgebra.add_mem _ hx hy

lemma isIntegral_adjoin_of_isIntegralOverIdeal (I : Ideal A) (f : A) (k : ℕ) (x : K) (hx : IsIntegralOverIdeal ((I ⊔ Ideal.span {f}) ^ k) x) :
    IsIntegral (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) (algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k) := by
  obtain ⟨n, a, ha, hxa⟩ := hx
  let c : ℕ → (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) := fun j =>
    ⟨algebraMap A (Localization.Away (algebraMap A K f)) (a j) * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (k * j),
      algebraMap_mul_invSelf_pow_mem_adjoin I f (k * j) (a j) (by rw [pow_mul]; exact ha j)⟩
  have hc : ∀ j, algebraMap (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) (Localization.Away (algebraMap A K f)) (c j) = algebraMap A (Localization.Away (algebraMap A K f)) (a j) * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (k * j) := fun j => rfl
  refine isIntegral_of_monic_equation (n := n) c ?_
  have key : ∀ i ∈ Finset.range (n + 1), algebraMap (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) (Localization.Away (algebraMap A K f)) (c (i + 1)) * (algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k) ^ (n - i) = (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (k * (n + 1)) * algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K (a (i + 1)) * x ^ (n - i)) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have e : k * (n + 1) = k * (i + 1) + k * (n - i) := by rw [← mul_add]; congr 1; omega
    rw [hc, algebraMap_away_eq_algebraMap_algebraMap (K := K) f, e, pow_add, map_mul, map_pow, mul_pow, ← pow_mul]
    ring
  have h3 : (algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) (Localization.Away (algebraMap A K f)) (c (i + 1)) * (algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k) ^ (n - i) = (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (k * (n + 1)) * algebraMap K (Localization.Away (algebraMap A K f)) (x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (a (i + 1)) * x ^ (n - i)) := by
    rw [map_add, map_sum, mul_add, Finset.mul_sum, Finset.sum_congr rfl key]
    congr 1
    rw [map_pow, mul_pow, ← pow_mul]
    ring
  rw [h3, hxa, map_zero, mul_zero]

private lemma field_mul_invSelf_pow_shift_aux (f : A) (x : K) (k j : ℕ) : algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k =
    algebraMap K (Localization.Away (algebraMap A K f)) (x * algebraMap A K f ^ j) * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (k + j) := by
  have h := algebraMap_mul_invSelf_eq_one (K := K) f
  rw [map_mul, map_pow, pow_add]
  calc algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k
      = algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k * (algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) * IsLocalization.Away.invSelf (algebraMap A K f)) ^ j := by rw [h, one_pow, mul_one]
    _ = _ := by ring

lemma exists_isIntegralOverIdeal_of_integral_equation (I : Ideal A) (f : A) (k : ℕ) (x1 : K) (n : ℕ) (γ : ℕ → A)
    (hγ : ∀ j, 1 ≤ j → j ≤ n + 1 → γ j ∈ (I ⊔ Ideal.span {f}) ^ (k * j))
    (hw : algebraMap K (Localization.Away (algebraMap A K f)) (x1 ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (γ (i + 1)) * x1 ^ (n - i)) = 0) :
    ∃ (k' : ℕ) (x : K), IsIntegralOverIdeal ((I ⊔ Ideal.span {f}) ^ k') x ∧
      algebraMap K (Localization.Away (algebraMap A K f)) x1 * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k = algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k' := by
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap A K f)) (Localization.Away (algebraMap A K f)) _).1 hw
  have hN' : algebraMap A K f ^ N * (x1 ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (γ (i + 1)) * x1 ^ (n - i)) = 0 := hN
  have hfJ : f ∈ I ⊔ Ideal.span {f} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  refine ⟨k + N, x1 * algebraMap A K f ^ N, ?_, field_mul_invSelf_pow_shift_aux f x1 k N⟩
  unfold IsIntegralOverIdeal
  classical
  refine ⟨n, fun j => if 1 ≤ j ∧ j ≤ n + 1 then γ j * f ^ (N * j) else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs with hj
    · rw [← pow_mul, add_mul, pow_add]
      exact Ideal.mul_mem_mul (hγ j hj.1 hj.2) (Ideal.pow_mem_pow hfJ _)
    · exact Ideal.zero_mem _
  · have key : ∀ i ∈ Finset.range (n + 1), algebraMap A K (if 1 ≤ i + 1 ∧ i + 1 ≤ n + 1 then γ (i + 1) * f ^ (N * (i + 1)) else 0) * (x1 * algebraMap A K f ^ N) ^ (n - i) = algebraMap A K f ^ (N * (n + 1)) * (algebraMap A K (γ (i + 1)) * x1 ^ (n - i)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [if_pos ⟨by omega, by omega⟩, map_mul, map_pow, mul_pow, ← pow_mul]
      have e : N * (n + 1) = N * (i + 1) + N * (n - i) := by rw [← mul_add]; congr 1; omega
      rw [e, pow_add]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← pow_mul]
    have h4 : x1 ^ (n + 1) * algebraMap A K f ^ (N * (n + 1)) + algebraMap A K f ^ (N * (n + 1)) * ∑ i ∈ Finset.range (n + 1), algebraMap A K (γ (i + 1)) * x1 ^ (n - i) = algebraMap A K f ^ (N * n) * (algebraMap A K f ^ N * (x1 ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap A K (γ (i + 1)) * x1 ^ (n - i))) := by
      rw [mul_add N n 1, mul_one, pow_add]; ring
    rw [h4, hN', mul_zero]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma chartMem_aux_lead {R : Type*} [CommRing R] (F u X : R) (a : ℕ) (ha : F ^ a * u ^ a = 1) :
    X = F ^ a * (X * u ^ a) := by
  linear_combination (-X) * ha

private lemma chartMem_aux_shift {R : Type*} [CommRing R] (X F u : R) (m E : ℕ) (h : F ^ E * u ^ E = 1) :
    X * u ^ m = X * F ^ E * u ^ (m + E) := by
  rw [pow_add]
  linear_combination (-(X * u ^ m)) * h

private lemma chartMem_aux_term {R : Type*} [CommRing R] (F u G X : R) (a b : ℕ) (ha : F ^ a * u ^ a = 1)
    (hb : F ^ b * u ^ b = 1) : G * X = F ^ a * F ^ b * (G * u ^ a * (X * u ^ b)) := by
  linear_combination (-(G * X * F ^ b * u ^ b)) * ha - (G * X) * hb

lemma exists_integral_equation_of_adjoin (I : Ideal A) (f : A) (y : (Localization.Away (algebraMap A K f))) (n : ℕ) (c : ℕ → (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}))
    (hc : y ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), algebraMap (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) (Localization.Away (algebraMap A K f)) (c (i + 1)) * y ^ (n - i) = 0) :
    ∃ (k : ℕ) (x : K), IsIntegralOverIdeal ((I ⊔ Ideal.span {f}) ^ k) x ∧ y = algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k := by
  classical
  choose e β hβ hrepr using fun j => exists_pow_repr_of_mem_adjoin (K := K) I f (c j).2
  obtain ⟨m, x0, hx0⟩ := IsLocalization.Away.surj (algebraMap A K f) y
  have hFu : algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) *
      (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) = 1 :=
    algebraMap_mul_invSelf_eq_one f
  have hpowFu : ∀ a : ℕ, algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) ^ a *
      (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ a = 1 := by
    intro a
    rw [← mul_pow, hFu, one_pow]
  have hy0 : y = algebraMap K (Localization.Away (algebraMap A K f)) x0 *
      (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ m := by
    rw [← hx0, mul_assoc, hpowFu, mul_one]
  obtain ⟨E, hE⟩ : ∃ E, ∀ j, j ≤ n + 1 → e j ≤ E :=
    ⟨∑ j ∈ Finset.range (n + 2), e j, fun j hj =>
      Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨k, hk⟩ : ∃ k, k = m + E := ⟨_, rfl⟩
  have hy1 : y = algebraMap K (Localization.Away (algebraMap A K f)) (x0 * algebraMap A K f ^ E) *
      (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k := by
    rw [hy0, hk, map_mul, map_pow]
    exact chartMem_aux_shift _ _ _ m E (hpowFu E)
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℕ → A, ∀ j, γ j = β j * f ^ (k * j - e j) := ⟨_, fun _ => rfl⟩
  have hfJ : f ∈ I ⊔ Ideal.span {f} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
  have hle : ∀ j, 1 ≤ j → j ≤ n + 1 → e j ≤ k * j := by
    intro j hj1 hj2
    calc e j ≤ E := hE j hj2
      _ ≤ k := by omega
      _ ≤ k * j := Nat.le_mul_of_pos_right k hj1
  have hγ : ∀ j, 1 ≤ j → j ≤ n + 1 → γ j ∈ (I ⊔ Ideal.span {f}) ^ (k * j) := by
    intro j hj1 hj2
    have hsplit : e j + (k * j - e j) = k * j := by have := hle j hj1 hj2; omega
    have hJpow : (I ⊔ Ideal.span {f}) ^ (k * j) =
        (I ⊔ Ideal.span {f}) ^ (e j) * (I ⊔ Ideal.span {f}) ^ (k * j - e j) := by
      rw [← pow_add, hsplit]
    rw [hγdef, hJpow]
    exact Ideal.mul_mem_mul (hβ j) (Ideal.pow_mem_pow hfJ _)
  have hcj : ∀ j, 1 ≤ j → j ≤ n + 1 →
      algebraMap _ (Localization.Away (algebraMap A K f)) (c j) =
        algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K (γ j)) *
          (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (k * j) := by
    intro j hj1 hj2
    have hsplit : e j + (k * j - e j) = k * j := by have := hle j hj1 hj2; omega
    show ((c j : Localization.Away (algebraMap A K f))) = _
    rw [hrepr j, algebraMap_mul_invSelf_pow_shift f (β j) (e j) (k * j - e j), hsplit, hγdef,
      algebraMap_away_eq_algebraMap_algebraMap]
  have hw : algebraMap K (Localization.Away (algebraMap A K f))
      ((x0 * algebraMap A K f ^ E) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
        algebraMap A K (γ (i + 1)) * (x0 * algebraMap A K f ^ E) ^ (n - i)) = 0 := by
    have key : algebraMap K (Localization.Away (algebraMap A K f))
        ((x0 * algebraMap A K f ^ E) ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
          algebraMap A K (γ (i + 1)) * (x0 * algebraMap A K f ^ E) ^ (n - i)) =
        algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) ^ (k * (n + 1)) *
          (y ^ (n + 1) + ∑ i ∈ Finset.range (n + 1),
            algebraMap _ (Localization.Away (algebraMap A K f)) (c (i + 1)) * y ^ (n - i)) := by
      rw [map_add, map_sum, mul_add, Finset.mul_sum]
      congr 1
      · rw [hy1, map_pow, mul_pow, ← pow_mul]
        exact chartMem_aux_lead _ _ _ _ (hpowFu _)
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hsplit : k * (n + 1) = k * (i + 1) + k * (n - i) := by
          rw [← mul_add]
          congr 1
          omega
        rw [hcj (i + 1) (by omega) (by omega), hy1, map_mul, map_pow, mul_pow, ← pow_mul, hsplit, pow_add]
        exact chartMem_aux_term _ _ _ _ _ _ (hpowFu _) (hpowFu _)
    rw [key, hc, mul_zero]
  obtain ⟨k', x, hx, hxeq⟩ :=
    exists_isIntegralOverIdeal_of_integral_equation I f k (x0 * algebraMap A K f ^ E) n γ hγ hw
  exact ⟨k', x, hx, hy1.trans hxeq⟩

theorem mem_normalizedBlowupChart_iff (I : Ideal A) (f : A) (y : (Localization.Away (algebraMap A K f))) :
    y ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) I f ↔
      ∃ (k : ℕ) (x : K), IsIntegralOverIdeal ((I ⊔ Ideal.span {f}) ^ k) x ∧ y = algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k := by
  have hmem : y ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) I f ↔
      IsIntegral (Algebra.adjoin A {x | ∃ g ∈ I, x = algebraMap A (Localization.Away (algebraMap A K f)) g * IsLocalization.Away.invSelf (algebraMap A K f)}) y := Iff.rfl
  rw [hmem]
  constructor
  · intro h
    obtain ⟨n, c, hc⟩ := exists_integral_equation_of_isIntegral h
    exact exists_integral_equation_of_adjoin I f y n c hc
  · rintro ⟨k, x, hx, rfl⟩
    exact isIntegral_adjoin_of_isIntegralOverIdeal I f k x hx

theorem mem_normalizedBlowupChart_iff' (I : Ideal A) (f : A) (hf : f ∈ I) (y : (Localization.Away (algebraMap A K f))) :
    y ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) I f ↔
      ∃ (k : ℕ) (x : K), IsIntegralOverIdeal (I ^ k) x ∧ y = algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k := by
  have hJ : I ⊔ Ideal.span {f} = I := sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hf)
  rw [mem_normalizedBlowupChart_iff, hJ]

lemma algebraMap_field_mul_invSelf_pow_shift (f : A) (x : K) (k j : ℕ) : algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k =
    algebraMap K (Localization.Away (algebraMap A K f)) (x * algebraMap A K f ^ j) * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ (k + j) := by
  have h1 := algebraMap_mul_invSelf_eq_one (K := K) f
  set t := (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) with ht
  set v := algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) with hv
  rw [map_mul, map_pow, pow_add, ← hv]
  calc algebraMap K _ x * t ^ k = algebraMap K _ x * t ^ k * (v * t) ^ j := by
        rw [h1, one_pow, mul_one]
    _ = _ := by ring

lemma mul_pow_eq_of_mul_invSelf_pow_eq (f : A) {x x' : K} {k k' : ℕ} (h : algebraMap K (Localization.Away (algebraMap A K f)) x * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k = algebraMap K (Localization.Away (algebraMap A K f)) x' * (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) ^ k') :
    algebraMap K (Localization.Away (algebraMap A K f)) (x * algebraMap A K f ^ k') = algebraMap K (Localization.Away (algebraMap A K f)) (x' * algebraMap A K f ^ k) := by
  have h1 := algebraMap_mul_invSelf_eq_one (K := K) f
  set t := (IsLocalization.Away.invSelf (algebraMap A K f) : Localization.Away (algebraMap A K f)) with ht
  set v := algebraMap K (Localization.Away (algebraMap A K f)) (algebraMap A K f) with hv
  rw [map_mul, map_mul, map_pow, map_pow, ← hv]
  calc algebraMap K _ x * v ^ k'
      = algebraMap K _ x * v ^ k' * (v * t) ^ k := by rw [h1, one_pow, mul_one]
    _ = (algebraMap K _ x * t ^ k) * v ^ k * v ^ k' := by ring
    _ = (algebraMap K _ x' * t ^ k') * v ^ k * v ^ k' := by rw [h]
    _ = algebraMap K _ x' * v ^ k * (v * t) ^ k' := by ring
    _ = algebraMap K _ x' * v ^ k := by rw [h1, one_pow, mul_one]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {c c' : A}
  (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))

include hc hc' in
lemma coe_reesMonomial_pow_diagonal (n : ℕ) : (((Q.generator hc * Q.generator hc') ^ n : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) =
    AddMonoidAlgebra.single (n, n) (algebraMap A K (c * c') ^ n) := by
  rw [SubmonoidClass.coe_pow, Subalgebra.coe_mul, coe_reesMonomial, coe_reesMonomial,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow, map_mul]
  congr 1
  ext <;> simp

include hc hc' in
lemma reesChart_value_well_defined {k k' : ℕ} {x x' : K} (hx : x ∈ Q.piece (k, k)) (hx' : x' ∈ Q.piece (k', k'))
    (h : algebraMap K (Localization.Away (algebraMap A K (c * c'))) x * (IsLocalization.Away.invSelf (algebraMap A K (c * c')) : Localization.Away (algebraMap A K (c * c'))) ^ k = algebraMap K (Localization.Away (algebraMap A K (c * c'))) x' * (IsLocalization.Away.invSelf (algebraMap A K (c * c')) : Localization.Away (algebraMap A K (c * c'))) ^ k') :
    algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k =
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k' := by
  have h2 := mul_pow_eq_of_mul_invSelf_pow_eq (K := K) (c * c') h
  obtain ⟨⟨m, N, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (algebraMap A K (c * c')))
    (Localization.Away (algebraMap A K (c * c')))).1 h2
  simp only at hm
  have key : Q.generator hx * (Q.generator hc * Q.generator hc') ^ (k' + N) =
      Q.generator hx' * (Q.generator hc * Q.generator hc') ^ (k + N) := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_reesMonomial_pow_diagonal hc hc',
      coe_reesMonomial_pow_diagonal hc hc', coe_reesMonomial, coe_reesMonomial,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
    have hidx : (k, k) + (k' + N, k' + N) = (k', k') + (k + N, k + N) := by
      ext <;> simp <;> omega
    rw [hidx]
    congr 1
    calc x * algebraMap A K (c * c') ^ (k' + N)
        = algebraMap A K (c * c') ^ N * (x * algebraMap A K (c * c') ^ k') := by ring
      _ = algebraMap A K (c * c') ^ N * (x' * algebraMap A K (c * c') ^ k) := hm
      _ = x' * algebraMap A K (c * c') ^ (k + N) := by ring
  have hu : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') *
      IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') = 1 :=
    IsLocalization.Away.mul_invSelf _
  calc algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) *
        IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k
      = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) *
        IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k *
        (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') *
          IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) ^ (k' + N) := by
        rw [hu, one_pow, mul_one]
    _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc')
          (Q.generator hx * (Q.generator hc * Q.generator hc') ^ (k' + N)) *
        IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ (k + (k' + N)) := by
        simp only [map_mul, map_pow]; ring
    _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc')
          (Q.generator hx' * (Q.generator hc * Q.generator hc') ^ (k + N)) *
        IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ (k' + (k + N)) := by
        rw [key, show k + (k' + N) = k' + (k + N) by omega]
    _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') *
        IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k' *
        (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') *
          IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) ^ (k + N) := by
        simp only [map_mul, map_pow]; ring
    _ = _ := by rw [hu, one_pow, mul_one]

end

theorem normalizedBlowupChart_embeds_reesChart : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartEmbedsReesChart.{u} := by
  intro A K _ _ _ _ _ 𝔠 IS Q hQ c c' hc hc' h1 h2
  have hf : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul h1 h2
  have hpiece : ∀ (k : ℕ) (x : K), IsIntegralOverIdeal ((𝔠 * (𝔠 * IS)) ^ k) x ↔ x ∈ Q.piece (k, k) := by
    intro k x
    rw [mem_reesGradedPiece_iff hQ (k, k) x]
    have e : (𝔠 * (𝔠 * IS)) ^ k = 𝔠 ^ ((k, k).1 + (k, k).2) * IS ^ (k, k).2 := by
      simp only [mul_pow, pow_add]; ring
    rw [e]
  have hf1 : algebraMap A K (c * c') ∈ Q.piece (1, 1) := by
    have h := Q.mul_mem_piece _ _ _ _ hc hc'
    rw [map_mul]; simpa using h
  have hfpow : ∀ j : ℕ, algebraMap A K (c * c') ^ j ∈ Q.piece (j, j) := by
    intro j
    induction j with
    | zero => rw [pow_zero]; exact Q.one_mem_piece
    | succ j ih =>
      have h := Q.mul_mem_piece _ _ _ _ ih hf1
      rw [pow_succ]; simpa using h
  have hrep : ∀ y : normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c'),
      ∃ (k : ℕ) (x : K) (_ : x ∈ Q.piece (k, k)),
        (y : Localization.Away (algebraMap A K (c * c'))) =
          algebraMap K (Localization.Away (algebraMap A K (c * c'))) x *
            IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ k := by
    intro y
    obtain ⟨k, x, hx, hy⟩ := (mem_normalizedBlowupChart_iff' (K := K) _ _ hf
      (y : Localization.Away (algebraMap A K (c * c')))).1 y.2
    exact ⟨k, x, (hpiece k x).1 hx, hy⟩
  choose kk xx hxx hyy using hrep
  have hu : algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') *
      IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') = 1 :=
    IsLocalization.Away.mul_invSelf _
  have val_eq : ∀ (y : normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) (k : ℕ) (x : K)
      (hx : x ∈ Q.piece (k, k)),
      (y : Localization.Away (algebraMap A K (c * c'))) =
          algebraMap K (Localization.Away (algebraMap A K (c * c'))) x *
            IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ k →
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (hxx y)) *
          IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ (kk y) =
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) *
          IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k :=
    fun y k x hx h => reesChart_value_well_defined hc hc' (hxx y) hx ((hyy y).symm.trans h)
  have back : ∀ (k k' : ℕ) (x x' : K) (hx : x ∈ Q.piece (k, k)) (hx' : x' ∈ Q.piece (k', k')),
      algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) *
          IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k =
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') *
          IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k' →
      algebraMap K (Localization.Away (algebraMap A K (c * c'))) x *
          IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ k =
        algebraMap K (Localization.Away (algebraMap A K (c * c'))) x' *
          IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ k' := by
    intro k k' x x' hx hx' h
    have h' : algebraMap Q.bigradedAlgebra (Q.Chart hc hc')
          (Q.generator hx * (Q.generator hc * Q.generator hc') ^ k') =
        algebraMap Q.bigradedAlgebra (Q.Chart hc hc')
          (Q.generator hx' * (Q.generator hc * Q.generator hc') ^ k) := by
      calc algebraMap Q.bigradedAlgebra (Q.Chart hc hc')
            (Q.generator hx * (Q.generator hc * Q.generator hc') ^ k')
          = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) *
              algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') ^ k' *
              (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') *
                IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) ^ k := by
            rw [hu, one_pow, mul_one, map_mul (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (Q.generator hx),
              map_pow (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (Q.generator hc * Q.generator hc')]
        _ = (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) *
              IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k) *
              algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') ^ (k + k') := by
            ring
        _ = (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') *
              IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ k') *
              algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') ^ (k + k') := by
            rw [h]
        _ = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx') *
              algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') ^ k *
              (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc') *
                IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) ^ k' := by
            ring
        _ = _ := by
            rw [hu, one_pow, mul_one, map_mul (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (Q.generator hx'),
              map_pow (algebraMap Q.bigradedAlgebra (Q.Chart hc hc')) (Q.generator hc * Q.generator hc')]
    obtain ⟨⟨m, N, rfl⟩, hN⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (Q.generator hc * Q.generator hc')) (Q.Chart hc hc')).1 h'
    have hN' := congrArg Subtype.val hN
    simp only [Subalgebra.coe_mul, coe_reesMonomial_pow_diagonal hc hc', coe_reesMonomial,
      AddMonoidAlgebra.single_mul_single] at hN'
    have hv : algebraMap A K (c * c') ^ N * (x * algebraMap A K (c * c') ^ k') =
        algebraMap A K (c * c') ^ N * (x' * algebraMap A K (c * c') ^ k) := by
      rcases AddMonoidAlgebra.single_inj.1 hN' with ⟨_, hv⟩ | ⟨hv1, hv2⟩
      exacts [hv, hv1.trans hv2.symm]
    rw [algebraMap_field_mul_invSelf_pow_shift (c * c') x k (N + k'),
      algebraMap_field_mul_invSelf_pow_shift (c * c') x' k' (N + k),
      show k + (N + k') = k' + (N + k) by omega]
    congr 2
    calc x * algebraMap A K (c * c') ^ (N + k')
        = algebraMap A K (c * c') ^ N * (x * algebraMap A K (c * c') ^ k') := by ring
      _ = algebraMap A K (c * c') ^ N * (x' * algebraMap A K (c * c') ^ k) := hv
      _ = x' * algebraMap A K (c * c') ^ (N + k) := by ring
  refine ⟨{ toFun := fun y => algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator (hxx y)) *
              IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ (kk y),
            map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_, ?_, ?_⟩
  · have h0 : (1 : K) ∈ Q.piece (0, 0) := Q.one_mem_piece
    have e := val_eq 1 0 1 h0 (by simp)
    rw [e, pow_zero, mul_one,
      show Q.generator h0 = 1 from Subtype.ext (by rw [coe_reesMonomial, Subalgebra.coe_one, AddMonoidAlgebra.one_def]; rfl),
      map_one]
  · intro y1 y2
    have hm : xx y1 * xx y2 ∈ Q.piece (kk y1 + kk y2, kk y1 + kk y2) := by
      have h := Q.mul_mem_piece _ _ _ _ (hxx y1) (hxx y2)
      rwa [Prod.mk_add_mk] at h
    rw [val_eq (y1 * y2) _ _ hm (by
        rw [Subalgebra.coe_mul, hyy y1, hyy y2,
          map_mul (algebraMap K (Localization.Away (algebraMap A K (c * c')))) (xx y1), pow_add]; ring),
      show Q.generator hm = Q.generator (hxx y1) * Q.generator (hxx y2) from Subtype.ext (by
        rw [Subalgebra.coe_mul, coe_reesMonomial, coe_reesMonomial, coe_reesMonomial,
          AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk]),
      map_mul, pow_add]
    ring
  · have h0 : (0 : K) ∈ Q.piece (0, 0) := zero_mem _
    rw [val_eq 0 0 0 h0 (by simp),
      show Q.generator h0 = 0 from Subtype.ext (by rw [coe_reesMonomial]; simp), map_zero, zero_mul]
  · intro y1 y2
    have ha : xx y1 * algebraMap A K (c * c') ^ kk y2 ∈ Q.piece (kk y1 + kk y2, kk y1 + kk y2) := by
      have h := Q.mul_mem_piece _ _ _ _ (hxx y1) (hfpow (kk y2))
      rwa [Prod.mk_add_mk] at h
    have hb : xx y2 * algebraMap A K (c * c') ^ kk y1 ∈ Q.piece (kk y1 + kk y2, kk y1 + kk y2) := by
      have h := Q.mul_mem_piece _ _ _ _ (hxx y2) (hfpow (kk y1))
      rwa [Prod.mk_add_mk, add_comm (kk y2)] at h
    have hab := add_mem ha hb
    have e1 := val_eq y1 _ _ ha (by
      rw [hyy y1]; exact algebraMap_field_mul_invSelf_pow_shift (c * c') (xx y1) (kk y1) (kk y2))
    have e2 := val_eq y2 _ _ hb (by
      rw [hyy y2, algebraMap_field_mul_invSelf_pow_shift (c * c') (xx y2) (kk y2) (kk y1), add_comm (kk y2)])
    have e3 := val_eq (y1 + y2) _ _ hab (by
      rw [Subalgebra.coe_add, hyy y1, hyy y2,
        algebraMap_field_mul_invSelf_pow_shift (c * c') (xx y1) (kk y1) (kk y2),
        algebraMap_field_mul_invSelf_pow_shift (c * c') (xx y2) (kk y2) (kk y1), add_comm (kk y2),
        RingHom.map_add, add_mul])
    rw [e3, e1, e2,
      show Q.generator hab = Q.generator ha + Q.generator hb from Subtype.ext (by
        rw [Subalgebra.coe_add, coe_reesMonomial, coe_reesMonomial, coe_reesMonomial, AddMonoidAlgebra.single_add]),
      RingHom.map_add, add_mul]
  · intro y1 y2 h
    apply Subtype.ext
    rw [hyy y1, hyy y2]
    exact back _ _ _ _ (hxx y1) (hxx y2) h
  · intro k x hx y hy
    exact val_eq y k x hx hy
  · intro z
    constructor
    · rintro ⟨k, x, hx, rfl⟩
      have hmem : algebraMap K (Localization.Away (algebraMap A K (c * c'))) x *
          IsLocalization.Away.invSelf (algebraMap A K (c * c')) ^ k ∈
            normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') :=
        (mem_normalizedBlowupChart_iff' (K := K) _ _ hf _).2 ⟨k, x, (hpiece k x).2 hx, rfl⟩
      exact ⟨⟨_, hmem⟩, val_eq ⟨_, hmem⟩ k x hx rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨kk y, xx y, hxx y, rfl⟩

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B] [IsLocalization (nonZeroDivisors A) K]

lemma exists_away_mul_eq_algebraMap (c : A) (l : (Localization.Away (algebraMap A K c))) :
    ∃ d : A, IsUnit (algebraMap A (Localization.Away (algebraMap A K c)) d) ∧ ∃ a : A, algebraMap A (Localization.Away (algebraMap A K c)) d * l = algebraMap A (Localization.Away (algebraMap A K c)) a := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (x := algebraMap A K c) l
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) x
  dsimp only at hs
  refine ⟨(s : A) * c ^ n, ?_, a, ?_⟩
  · rw [map_mul, map_pow]
    refine IsUnit.mul ?_ (IsUnit.pow _ ?_)
    · rw [algebraMap_away_eq_algebraMap_algebraMap (K := K) c]
      exact (IsLocalization.map_units K s).map _
    · rw [algebraMap_away_eq_algebraMap_algebraMap (K := K) c]
      exact IsLocalization.Away.algebraMap_isUnit _
  · rw [map_mul, map_pow, algebraMap_away_eq_algebraMap_algebraMap (K := K) c (s : A),
      algebraMap_away_eq_algebraMap_algebraMap (K := K) c c, algebraMap_away_eq_algebraMap_algebraMap (K := K) c a,
      mul_assoc, mul_comm _ l, hx, ← map_mul, mul_comm, hs]

lemma exists_tensor_mul_eq_tmul_one (c : A) (t : B ⊗[A] (Localization.Away (algebraMap A K c))) :
    ∃ d : A, IsUnit (algebraMap A (Localization.Away (algebraMap A K c)) d) ∧ ∃ b : B, ((1 : B) ⊗ₜ[A] algebraMap A (Localization.Away (algebraMap A K c)) d) * t = b ⊗ₜ[A] (1 : (Localization.Away (algebraMap A K c))) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, by simp, 0, by simp⟩
  | tmul b l =>
    obtain ⟨d, hd, a, ha⟩ := exists_away_mul_eq_algebraMap (K := K) c l
    refine ⟨d, hd, a • b, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ha,
      show algebraMap A (Localization.Away (algebraMap A K c)) a = a • (1 : Localization.Away (algebraMap A K c)) from
        Algebra.algebraMap_eq_smul_one a, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨d₁, hd₁, b₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, b₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, by rw [map_mul]; exact hd₁.mul hd₂, d₂ • b₁ + d₁ • b₂, ?_⟩
    have hsplit : ((1 : B) ⊗ₜ[A] algebraMap A (Localization.Away (algebraMap A K c)) (d₁ * d₂)) =
        ((1 : B) ⊗ₜ[A] algebraMap A (Localization.Away (algebraMap A K c)) d₁) *
          ((1 : B) ⊗ₜ[A] algebraMap A (Localization.Away (algebraMap A K c)) d₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
    have key : ∀ (x y u v : B ⊗[A] (Localization.Away (algebraMap A K c))),
        x * y * u + x * y * v = y * (x * u) + x * (y * v) := fun _ _ _ _ => by ring
    rw [mul_add, hsplit, key, e₁, e₂, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, one_mul, mul_one, mul_one, TensorProduct.add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]

lemma tensor_away_hom_injective (hB : Function.Injective (algebraMap B KB)) (c : A) (ψ : B ⊗[A] (Localization.Away (algebraMap A K c)) →ₐ[B] (Localization.Away (algebraMap B KB (algebraMap A B c)))) :
    Function.Injective ψ := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨d, hd, b, hb⟩ := exists_tensor_mul_eq_tmul_one (K := K) (B := B) c t
  have hψb : ψ (b ⊗ₜ[A] (1 : Localization.Away (algebraMap A K c))) = 0 := by
    rw [← hb, map_mul, ht, mul_zero]
  have hψb' : algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (algebraMap B KB b) = 0 := by
    rw [← algebraMap_away_eq_algebraMap_algebraMap (A := B) (K := KB) (algebraMap A B c) b, ← hψb,
      ← ψ.commutes b, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  obtain ⟨⟨m, n, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap B KB (algebraMap A B c))) _ _).1 hψb'
  have hb0 : (algebraMap A B c) ^ n * b = 0 := by
    apply hB
    rw [map_mul, map_pow, map_zero]
    exact hm
  have htb : b ⊗ₜ[A] (1 : Localization.Away (algebraMap A K c)) = 0 := by
    have h1 : (1 : Localization.Away (algebraMap A K c)) =
        algebraMap A (Localization.Away (algebraMap A K c)) (c ^ n) *
          (IsLocalization.Away.invSelf (algebraMap A K c) : Localization.Away (algebraMap A K c)) ^ n := by
      rw [map_pow, ← mul_pow, algebraMap_away_eq_algebraMap_algebraMap (K := K) c c, IsLocalization.Away.mul_invSelf,
        one_pow]
    rw [h1, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, map_pow, hb0,
      TensorProduct.zero_tmul]
  have hu : IsUnit ((1 : B) ⊗ₜ[A] algebraMap A (Localization.Away (algebraMap A K c)) d) := by
    have := hd.map (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := Localization.Away (algebraMap A K c)))
    rwa [Algebra.TensorProduct.includeRight_apply] at this
  rw [htb] at hb
  exact (hu.mul_right_eq_zero).1 hb

variable [IsLocalization (nonZeroDivisors B) KB] [Algebra A KB] [IsScalarTower A B KB]

theorem exists_normalizedBlowupChart_tensor_equiv [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B]
    (hNorm : Desingularization.FunctorialResolution.Ingredients.NormalizationSmoothBaseChange.{u}) (φ : K →ₐ[A] KB) (𝔟 : Ideal A) (c : A) :
    ∃ Φ : TensorProduct A B (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 c) ≃ₐ[B]
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := KB) (𝔟.map (algebraMap A B)) (algebraMap A B c),
      ∀ (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 c) (b : B) (x : K) (n : ℕ),
        (y : (Localization.Away (algebraMap A K c))) = algebraMap K (Localization.Away (algebraMap A K c)) x * (IsLocalization.Away.invSelf (algebraMap A K c) : Localization.Away (algebraMap A K c)) ^ n →
        ((Φ (b ⊗ₜ y) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := KB) _ _) : (Localization.Away (algebraMap B KB (algebraMap A B c)))) =
          algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (algebraMap B KB b * φ x) * (IsLocalization.Away.invSelf (algebraMap B KB (algebraMap A B c)) : Localization.Away (algebraMap B KB (algebraMap A B c))) ^ n := by
  classical
  haveI : Module.Flat A B := inferInstance
  have hB : Function.Injective (algebraMap B KB) := algebraMap_smooth_totalRing_injective
  have hφc : φ (algebraMap A K c) = algebraMap B KB (algebraMap A B c) := by
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B KB]
  have hcomm : φ.toRingHom.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) := by
    ext a
    simp [IsScalarTower.algebraMap_apply A B KB]
  
  let θ : Localization.Away (algebraMap A K c) →+* Localization.Away (algebraMap B KB (algebraMap A B c)) :=
    IsLocalization.Away.lift (algebraMap A K c)
      (g := (algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c)))).comp φ.toRingHom)
      (by
        show IsUnit (algebraMap KB _ (φ (algebraMap A K c)))
        rw [hφc]
        exact IsLocalization.Away.algebraMap_isUnit _)
  have hθK : ∀ x : K, θ (algebraMap K _ x) = algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (φ x) := by
    intro x
    exact IsLocalization.lift_eq _ _
  have hθinv : θ (IsLocalization.Away.invSelf (algebraMap A K c)) = IsLocalization.Away.invSelf (algebraMap B KB (algebraMap A B c)) := by
    have h1 : algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (algebraMap B KB (algebraMap A B c)) * θ (IsLocalization.Away.invSelf (algebraMap A K c)) = 1 := by
      calc algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (algebraMap B KB (algebraMap A B c)) * θ (IsLocalization.Away.invSelf (algebraMap A K c))
          = θ (algebraMap K _ (algebraMap A K c)) * θ (IsLocalization.Away.invSelf (algebraMap A K c)) := by rw [hθK, hφc]
        _ = 1 := by rw [← map_mul, algebraMap_mul_invSelf_eq_one, map_one]
    have h2 := algebraMap_mul_invSelf_eq_one (A := B) (K := KB) (algebraMap A B c)
    rw [← one_mul (θ _), ← h2, mul_comm (algebraMap KB _ _), mul_assoc, h1, mul_one]
  have hθform : ∀ (x : K) (n : ℕ), θ (algebraMap K _ x * IsLocalization.Away.invSelf (algebraMap A K c) ^ n) =
      algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (φ x) * IsLocalization.Away.invSelf (algebraMap B KB (algebraMap A B c)) ^ n := by
    intro x n
    rw [map_mul, map_pow, hθK, hθinv]
  have hθA : ∀ a : A, θ (algebraMap A _ a) = algebraMap A (Localization.Away (algebraMap B KB (algebraMap A B c))) a := by
    intro a
    rw [algebraMap_away_eq_algebraMap_algebraMap, hθK, AlgHom.commutes,
      IsScalarTower.algebraMap_apply A KB (Localization.Away (algebraMap B KB (algebraMap A B c)))]
  have hJ : ∀ k : ℕ, (Ideal.map (algebraMap A B) 𝔟 ⊔ Ideal.span {algebraMap A B c}) ^ k = Ideal.map (algebraMap A B) ((𝔟 ⊔ Ideal.span {c}) ^ k) := by
    intro k
    rw [Ideal.map_pow, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
  have hmem : ∀ y ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 c,
      θ y ∈ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := KB) (𝔟.map (algebraMap A B)) (algebraMap A B c) := by
    intro y hy
    obtain ⟨k, x, hx, rfl⟩ := (mem_normalizedBlowupChart_iff 𝔟 c y).1 hy
    rw [hθform]
    refine (mem_normalizedBlowupChart_iff _ _ _).2 ⟨k, φ x, ?_, rfl⟩
    rw [hJ]
    exact integralOverIdeal_map φ.toRingHom hcomm hx
  
  let NA := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 c
  let NB := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := KB) (𝔟.map (algebraMap A B)) (algebraMap A B c)
  let θL : Localization.Away (algebraMap A K c) →ₐ[A] Localization.Away (algebraMap B KB (algebraMap A B c)) :=
    { θ with commutes' := hθA }
  let θN : NA →ₐ[A] NB :=
    { (θ.comp (NA.val.toRingHom)).codRestrict NB (fun y => hmem y y.2) with
      commutes' := fun a => Subtype.ext (by
        show θ (algebraMap A _ a) = _
        rw [hθA]
        rfl) }
  let Φ0 : TensorProduct A B NA →ₐ[B] NB :=
    Algebra.TensorProduct.lift (Algebra.ofId B NB) θN (fun _ _ => Commute.all _ _)
  let ψ : TensorProduct A B (Localization.Away (algebraMap A K c)) →ₐ[B] Localization.Away (algebraMap B KB (algebraMap A B c)) :=
    Algebra.TensorProduct.lift (Algebra.ofId B _) θL (fun _ _ => Commute.all _ _)
  have hψinj : Function.Injective ψ := tensor_away_hom_injective hB c ψ
  have hTinj : Function.Injective (LinearMap.lTensor B (NA.val.toLinearMap)) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hΦψ : ∀ t, ((Φ0 t : NB) : Localization.Away (algebraMap B KB (algebraMap A B c))) = ψ (LinearMap.lTensor B (NA.val.toLinearMap) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b y =>
      simp [Φ0, ψ, Algebra.TensorProduct.lift_tmul, θN, θL]
    | add t1 t2 h1 h2 => simp only [map_add, Subalgebra.coe_add, h1, h2]
  have hformula : ∀ (y : NA) (b : B) (x : K) (n : ℕ),
      (y : Localization.Away (algebraMap A K c)) = algebraMap K (Localization.Away (algebraMap A K c)) x * IsLocalization.Away.invSelf (algebraMap A K c) ^ n →
      ((Φ0 (b ⊗ₜ y) : NB) : Localization.Away (algebraMap B KB (algebraMap A B c))) =
        algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (algebraMap B KB b * φ x) * IsLocalization.Away.invSelf (algebraMap B KB (algebraMap A B c)) ^ n := by
    intro y b x n hy
    have : ((Φ0 (b ⊗ₜ y) : NB) : Localization.Away (algebraMap B KB (algebraMap A B c))) = algebraMap B _ b * θ y := by
      simp [Φ0, Algebra.TensorProduct.lift_tmul, θN]
    rw [this, hy, hθform, map_mul, IsScalarTower.algebraMap_apply B KB (Localization.Away (algebraMap B KB (algebraMap A B c))), mul_assoc]
  have hinj : Function.Injective Φ0 := by
    intro t1 t2 h
    apply hTinj
    apply hψinj
    rw [← hΦψ, ← hΦψ, h]
  have hsurj : Function.Surjective Φ0 := by
    intro z
    obtain ⟨k, x', hx', hz⟩ := (mem_normalizedBlowupChart_iff (𝔟.map (algebraMap A B)) (algebraMap A B c) (z : Localization.Away (algebraMap B KB (algebraMap A B c)))).1 z.2
    rw [hJ] at hx'
    have hint : IsIntegral B x' := by
      obtain ⟨m, a, -, ha⟩ := hx'
      exact isIntegral_of_monic_equation a ha
    obtain ⟨δ, hδ, e, he⟩ := exists_nonZeroDivisor_mul_mem_of_isIntegral (A := A) (K := K) (B := B) (KB := KB) hNorm φ hint
    have he1 : IsIntegralOverIdeal (Ideal.span {algebraMap A B δ} * Ideal.map (algebraMap A B) ((𝔟 ⊔ Ideal.span {c}) ^ k)) e :=
      integralOverIdeal_scale_up hB hx' he
    have he2 : e ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet
        (Ideal.map (algebraMap A B) (Ideal.span {δ} * (𝔟 ⊔ Ideal.span {c}) ^ k)) := by
      rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton]
      exact (integralOverIdeal_self_iff _ e).1 he1
    have hIC := Desingularization.FunctorialResolution.integral_closure_ideal_smooth_base_change A B (Ideal.span {δ} * (𝔟 ⊔ Ideal.span {c}) ^ k)
    have he3 : e ∈ Ideal.span (algebraMap A B '' Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {δ} * (𝔟 ⊔ Ideal.span {c}) ^ k)) := by
      have : e ∈ (↑(Ideal.span (algebraMap A B '' Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {δ} * (𝔟 ⊔ Ideal.span {c}) ^ k))) : Set B) := by
        rw [hIC]
        exact he2
      exact this
    have hδu : IsUnit (algebraMap A K δ) := IsLocalization.map_units K ⟨δ, hδ⟩
    have key : ∀ e' ∈ Ideal.span (algebraMap A B '' Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {δ} * (𝔟 ⊔ Ideal.span {c}) ^ k)),
        ∃ t, ((Φ0 t : NB) : Localization.Away (algebraMap B KB (algebraMap A B c))) =
          algebraMap KB (Localization.Away (algebraMap B KB (algebraMap A B c))) (φ (↑hδu.unit⁻¹) * algebraMap B KB e') * IsLocalization.Away.invSelf (algebraMap B KB (algebraMap A B c)) ^ k := by
      intro e' he'
      induction he' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨a, ha, rfl⟩ := hw
        have ha' : IsIntegralOverIdeal (K := A) (Ideal.span {δ} * (𝔟 ⊔ Ideal.span {c}) ^ k) a := (integralOverIdeal_self_iff _ a).2 ha
        have hxa : IsIntegralOverIdeal ((𝔟 ⊔ Ideal.span {c}) ^ k) ((↑hδu.unit⁻¹ : K) * algebraMap A K a) := by
          refine integralOverIdeal_scale_down ha' hδu ?_
          rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
        let y : NA := ⟨algebraMap K _ ((↑hδu.unit⁻¹ : K) * algebraMap A K a) * IsLocalization.Away.invSelf (algebraMap A K c) ^ k,
          (mem_normalizedBlowupChart_iff 𝔟 c _).2 ⟨k, _, hxa, rfl⟩⟩
        refine ⟨(1 : B) ⊗ₜ y, ?_⟩
        rw [hformula y 1 _ k rfl, map_one, one_mul, map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply A B KB]
      | zero => exact ⟨0, by simp⟩
      | add w1 w2 _ _ h1 h2 =>
        obtain ⟨t1, ht1⟩ := h1
        obtain ⟨t2, ht2⟩ := h2
        refine ⟨t1 + t2, ?_⟩
        rw [map_add, Subalgebra.coe_add, ht1, ht2, map_add, mul_add, map_add, add_mul]
      | smul b w _ h =>
        obtain ⟨t, ht⟩ := h
        refine ⟨b • t, ?_⟩
        rw [map_smul, Subalgebra.coe_smul, ht, Algebra.smul_def, smul_eq_mul, map_mul,
          IsScalarTower.algebraMap_apply B KB (Localization.Away (algebraMap B KB (algebraMap A B c))), ← mul_assoc, ← map_mul]
        congr 2
        rw [← map_mul, map_mul (algebraMap B KB) b w]
        congr 1
        ring
    obtain ⟨t, ht⟩ := key e he3
    refine ⟨t, Subtype.ext ?_⟩
    have hδφ : algebraMap B KB (algebraMap A B δ) = φ (algebraMap A K δ) := by
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A B KB]
    rw [ht, hz, ← he, hδφ, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]
  refine ⟨AlgEquiv.ofBijective Φ0 ⟨hinj, hsurj⟩, ?_⟩
  intro y b x n hy
  exact hformula y b x n hy

end

theorem normalizedBlowupChart_smooth_base_change_of_normal (hNorm : Desingularization.FunctorialResolution.Ingredients.NormalizationSmoothBaseChange.{u}) : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSmoothBaseChange.{u} := by
  unfold Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSmoothBaseChange
  intro k _ A K B KB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φK hφ 𝔟 c
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : Algebra A KB := ((algebraMap B KB).comp (algebraMap A B)).toAlgebra
  haveI : IsScalarTower A B KB := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ : K →ₐ[A] KB :=
    { φK with commutes' := fun a => RingHom.congr_fun hφ a }
  obtain ⟨Φ, hΦ⟩ := exists_normalizedBlowupChart_tensor_equiv (A := A) (K := K) (B := B) (KB := KB) hNorm φ 𝔟 c
  exact ⟨Φ, fun y b x n hy => hΦ y b x n hy⟩

theorem normalizedBlowupChart_embeds_reesChart_and_base_change :
    Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartEmbedsReesChart.{u} ∧ (Desingularization.FunctorialResolution.Ingredients.NormalizationSmoothBaseChange.{u} → Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSmoothBaseChange.{u}) := by
  exact ⟨normalizedBlowupChart_embeds_reesChart, normalizedBlowupChart_smooth_base_change_of_normal⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
