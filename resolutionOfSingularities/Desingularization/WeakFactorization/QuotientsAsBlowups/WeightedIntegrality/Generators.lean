import Desingularization.WeakFactorization.QuotientsAsBlowups.WeightedIntegrality.Basic
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization LaurentPolynomial

universe u

namespace WeightedIntegrality

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mem_deg_iff (F : GradedExtension k K L) {n : ℤ} {x : L} : x ∈ F.homogeneousPart n ↔ ∃ g, x = F.embedding g * F.gradingElement ^ n := by
  exact F.mem_grading_iff n x

theorem parameter_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

theorem monomial_pow (F : GradedExtension k K L) (a : K) (δ : ℤ) (m : ℕ) :
    (F.embedding a * F.gradingElement ^ δ) ^ m = F.embedding (a ^ m) * F.gradingElement ^ (δ * m) := by
  rw [mul_pow, map_pow, ← zpow_natCast (F.gradingElement ^ δ), ← zpow_mul]

theorem monomial_inv (F : GradedExtension k K L) (c : K) (e : ℤ) : (F.embedding c * F.gradingElement ^ e)⁻¹ = F.embedding c⁻¹ * F.gradingElement ^ (-e) := by
  rw [mul_inv, map_inv₀, zpow_neg]

theorem monomial_mul_monomial_of_add_eq_zero (F : GradedExtension k K L) {a b : K} {p q : ℤ} (h : p + q = 0) :
    F.embedding a * F.gradingElement ^ p * (F.embedding b * F.gradingElement ^ q) = F.embedding (a * b) := by
  have hne := parameter_ne_zero F
  have ht : F.gradingElement ^ p * F.gradingElement ^ q = 1 := by
    rw [← zpow_add₀ hne, h, zpow_zero]
  rw [map_mul]
  linear_combination (F.embedding a * F.embedding b) * ht

theorem map_inj (F : GradedExtension k K L) {x y : K} (h : F.embedding x = F.embedding y) : x = y := by
  exact (F.embedding : K →+* L).injective h

variable {T0 : Subalgebra k K} {c : K} {s : ℤ} {N : ℕ}

theorem integralWithWeight_of_generator (F : GradedExtension k K L) (hs : s = 1 ∨ s = -1) (a : K) (δ : ℤ)
    (hdiv : δ ≠ 0 → δ.natAbs ∣ N) (h0 : δ = 0 → ∃ x ∈ T0, F.embedding x = F.embedding a * F.gradingElement ^ δ)
    (hp : 0 < s * δ → ∃ x ∈ T0, F.embedding x = (F.embedding a * F.gradingElement ^ δ) ^ (N / δ.natAbs) * (F.embedding c * F.gradingElement ^ (s * N))⁻¹)
    (hm : s * δ < 0 → ∃ x ∈ T0, F.embedding x = (F.embedding a * F.gradingElement ^ δ) ^ (N / δ.natAbs) * (F.embedding c * F.gradingElement ^ (s * N))) :
    IntegralWithWeight T0 c s N δ a := by
  unfold IntegralWithWeight
  have mem_int : ∀ z ∈ T0, IsIntegral T0 z := fun z hz =>
    isIntegral_algebraMap (R := T0) (A := K) (x := (⟨z, hz⟩ : T0))
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rcases lt_trichotomy (s * δ) 0 with hneg | hzero | hpos
  · have hδ : δ ≠ 0 := by rintro rfl; simp at hneg
    obtain ⟨x, hx, hxe⟩ := hm hneg
    set M := N / δ.natAbs with hMdef
    have hN : M * δ.natAbs = N := Nat.div_mul_cancel (hdiv hδ)
    have hsδ : s * δ = -(δ.natAbs : ℤ) := by rcases hs with rfl | rfl <;> omega
    have hδM : δ * (M : ℤ) + s * N = 0 := by
      have e1 : δ = s * (s * δ) := by rw [← mul_assoc, hs2, one_mul]
      rw [e1, hsδ, ← hN]
      push_cast
      ring
    rw [monomial_pow, monomial_mul_monomial_of_add_eq_zero F hδM] at hxe
    have hxv := map_inj F hxe
    have key : a ^ N * c ^ (-(δ * s)) = x ^ δ.natAbs := by
      rw [hxv, ← hN, mul_pow, pow_mul]
      congr 1
      rw [mul_comm δ s, hsδ, neg_neg, zpow_natCast]
    rw [key]
    exact mem_int _ (T0.pow_mem hx _)
  · have hδ : δ = 0 := by rcases hs with rfl | rfl <;> omega
    subst hδ
    obtain ⟨x, hx, hxe⟩ := h0 rfl
    rw [zpow_zero, mul_one] at hxe
    rw [← map_inj F hxe]
    simp only [zero_mul, neg_zero, zpow_zero, mul_one]
    exact mem_int _ (T0.pow_mem hx _)
  · have hδ : δ ≠ 0 := by rintro rfl; simp at hpos
    obtain ⟨x, hx, hxe⟩ := hp hpos
    set M := N / δ.natAbs with hMdef
    have hN : M * δ.natAbs = N := Nat.div_mul_cancel (hdiv hδ)
    have hsδ : s * δ = (δ.natAbs : ℤ) := by rcases hs with rfl | rfl <;> omega
    have hδM : δ * (M : ℤ) + -(s * N) = 0 := by
      have e1 : δ = s * (s * δ) := by rw [← mul_assoc, hs2, one_mul]
      rw [e1, hsδ, ← hN]
      push_cast
      ring
    rw [monomial_pow, monomial_inv, monomial_mul_monomial_of_add_eq_zero F hδM] at hxe
    have hxv := map_inj F hxe
    have key : a ^ N * c ^ (-(δ * s)) = x ^ δ.natAbs := by
      rw [hxv, ← hN, mul_pow, pow_mul]
      congr 1
      rw [mul_comm δ s, hsδ, zpow_neg, zpow_natCast, inv_pow]
    rw [key]
    exact mem_int _ (T0.pow_mem hx _)

end WeightedIntegrality
end Desingularization.WeakFactorization.QuotientsAsBlowups
