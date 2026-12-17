import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralOverIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

section

variable {B : Type u} [CommRing B]

theorem scale_monic_equation (s x : B) (n : ℕ) (c : ℕ → B) :
    s ^ n * (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) =
      (s * x) ^ n + ∑ i ∈ Finset.range n, (s ^ (n - i) * c (n - i)) * (s * x) ^ i := by
  rw [mul_add, mul_pow, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := (Finset.mem_range.mp hi).le
  rw [mul_pow, ← pow_sub_mul_pow s hin]
  ring

theorem map_monic_equation {B' : Type u} [CommRing B'] (f : B →+* B') (x : B) (n : ℕ) (c : ℕ → B) :
    f (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) =
      f x ^ n + ∑ i ∈ Finset.range n, f (c (n - i)) * f x ^ i := by
  simp only [map_add, map_sum, map_mul, map_pow]

theorem isIntegralOverIdeal_of_mem {L : Ideal B} {x : B} (hx : x ∈ L) : IsIntegralOverIdeal L x := by
  refine ⟨1, fun i => if i = 1 then -x else 0, fun i => ?_, ?_⟩
  · by_cases h : i = 1
    · subst h
      simpa using L.neg_mem hx
    · simp [h]
  · simp

theorem isIntegralOverIdeal_mul_pow {L : Ideal B} {y t : B} {e d : ℕ} (hy : IsIntegralOverIdeal (L ^ e) y) (ht : t ∈ L) (hed : e ≤ d) :
    IsIntegralOverIdeal (L ^ d) (y * t ^ (d - e)) := by
  obtain ⟨n, c, hc, heq⟩ := hy
  refine ⟨n, fun j => t ^ ((d - e) * j) * c j, fun j => ?_, ?_⟩
  · have h1 : t ^ ((d - e) * j) ∈ (L ^ (d - e)) ^ j := by
      rw [pow_mul]
      exact Ideal.pow_mem_pow (Ideal.pow_mem_pow ht _) _
    have h2 := Ideal.mul_mem_mul h1 (hc j)
    rw [← pow_mul, ← pow_mul, ← pow_add, ← add_mul, Nat.sub_add_cancel hed] at h2
    show _ ∈ (L ^ d) ^ j
    rw [← pow_mul]
    exact h2
  · have key := scale_monic_equation (t ^ (d - e)) y n c
    rw [heq, mul_zero] at key
    rw [key]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm (d - e) (n - i), pow_mul]
      ring

end

section

variable {A C : Type u} [CommRing A] [CommRing C]

def chartSubringGenerators (ι : A →+* C) (I : Ideal A) (α : C) : Set C :=
  {c | ∃ (e : ℕ) (x : A), x ∈ I ^ e ∧ α ^ e * c = ι x}

def chartSubring (ι : A →+* C) (I : Ideal A) (α : C) : Subring C :=
  Subring.closure (chartSubringGenerators ι I α)

theorem subset_chartSubring (ι : A →+* C) (I : Ideal A) (α : C) :
    chartSubringGenerators ι I α ⊆ (chartSubring ι I α : Set C) := by
  exact Subring.subset_closure

theorem mem_chartSubring_of (ι : A →+* C) (I : Ideal A) (α : C) {c : C} (e : ℕ) (x : A) (hx : x ∈ I ^ e)
    (h : α ^ e * c = ι x) : c ∈ chartSubring ι I α := by
  exact subset_chartSubring ι I α ⟨e, x, hx, h⟩

def chartSubringOfMem (ι : A →+* C) (I : Ideal A) (a : A) (ha : a ∈ I) : Subring C where
  carrier := chartSubringGenerators ι I (ι a)
  mul_mem' := by
    rintro c c' ⟨e, x, hx, hc⟩ ⟨f, y, hy, hc'⟩
    refine ⟨e + f, x * y, ?_, ?_⟩
    · rw [pow_add]; exact Ideal.mul_mem_mul hx hy
    · rw [map_mul, ← hc, ← hc']; ring
  one_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro c c' ⟨e, x, hx, hc⟩ ⟨f, y, hy, hc'⟩
    refine ⟨e + f, x * a ^ f + y * a ^ e, ?_, ?_⟩
    · rw [pow_add]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul hx (Ideal.pow_mem_pow ha f)) ?_
      rw [mul_comm (I ^ e)]
      exact Ideal.mul_mem_mul hy (Ideal.pow_mem_pow ha e)
    · rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hc, ← hc']; ring
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro c ⟨e, x, hx, hc⟩
    exact ⟨e, -x, (I ^ e).neg_mem hx, by rw [map_neg, ← hc]; ring⟩

theorem mem_chartSubring_iff (ι : A →+* C) (I : Ideal A) (a : A) (ha : a ∈ I) (c : C) :
    c ∈ chartSubring ι I (ι a) ↔ ∃ (e : ℕ) (x : A), x ∈ I ^ e ∧ ι a ^ e * c = ι x := by
  constructor
  · intro hc
    have hle : chartSubring ι I (ι a) ≤ chartSubringOfMem ι I a ha :=
      Subring.closure_le.mpr fun _ h => h
    exact hle hc
  · rintro ⟨e, x, hx, h⟩
    exact mem_chartSubring_of ι I (ι a) e x hx h

end

end Desingularization.FunctorialResolution.IntegralClosurePowers
