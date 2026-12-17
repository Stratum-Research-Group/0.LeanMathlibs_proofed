import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.IntegralOverIdeal
open AlgebraicGeometry CategoryTheory Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

section

variable {B : Type u} [CommRing B]

theorem pow_mul_pow_add_sum_mul_pow (s x : B) (n : ℕ) (c : ℕ → B) :
    s ^ n * (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) =
      (s * x) ^ n + ∑ i ∈ Finset.range n, (s ^ (n - i) * c (n - i)) * (s * x) ^ i := by
  rw [mul_add, Finset.mul_sum, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := (Finset.mem_range.mp hi).le
  calc s ^ n * (c (n - i) * x ^ i) = s ^ (n - i + i) * (c (n - i) * x ^ i) := by
        rw [Nat.sub_add_cancel hi']
    _ = _ := by ring

theorem map_pow_add_sum_mul_pow {B' : Type u} [CommRing B'] (f : B →+* B') (x : B) (n : ℕ) (c : ℕ → B) :
    f (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) =
      f x ^ n + ∑ i ∈ Finset.range n, f (c (n - i)) * f x ^ i := by
  simp [map_add, map_sum, map_mul, map_pow]

theorem isIntegralOverIdeal_of_mem {L : Ideal B} {x : B} (hx : x ∈ L) : IsIntegralOverIdeal L x := by
  classical
  refine ⟨1, fun i ↦ if i = 1 then -x else 0, fun i ↦ ?_, ?_⟩
  · by_cases h : i = 1
    · subst h; simp only [if_true, pow_one]; exact L.neg_mem hx
    · simp only [h, if_false]; exact Submodule.zero_mem _
  · simp

theorem isIntegralOverIdeal_pow_mul_pow {L : Ideal B} {y t : B} {e d : ℕ} (hy : IsIntegralOverIdeal (L ^ e) y) (ht : t ∈ L) (hed : e ≤ d) :
    IsIntegralOverIdeal (L ^ d) (y * t ^ (d - e)) := by
  obtain ⟨n, c, hc, h⟩ := hy
  refine ⟨n, fun k ↦ (t ^ (d - e)) ^ k * c k, fun k ↦ ?_, ?_⟩
  · have h1 : (t ^ (d - e)) ^ k ∈ (L ^ (d - e)) ^ k := Ideal.pow_mem_pow (Ideal.pow_mem_pow ht _) k
    have h2 := Ideal.mul_mem_mul h1 (hc k)
    rwa [← mul_pow, ← pow_add, Nat.sub_add_cancel hed] at h2
  · have := pow_mul_pow_add_sum_mul_pow (t ^ (d - e)) y n c
    rw [h, mul_zero] at this
    rw [mul_comm y]
    exact this.symm

end

section

variable {A C : Type u} [CommRing A] [CommRing C]

def chartSubset (ι : A →+* C) (I : Ideal A) (α : C) : Set C :=
  {c | ∃ (e : ℕ) (x : A), x ∈ I ^ e ∧ α ^ e * c = ι x}

def chartSubring (ι : A →+* C) (I : Ideal A) (α : C) : Subring C :=
  Subring.closure (chartSubset ι I α)

theorem chartSubset_subset_chartSubring (ι : A →+* C) (I : Ideal A) (α : C) :
    chartSubset ι I α ⊆ (chartSubring ι I α : Set C) :=
  Subring.subset_closure

theorem mem_chartSubring_of_pow_mul_eq (ι : A →+* C) (I : Ideal A) (α : C) {c : C} (e : ℕ) (x : A) (hx : x ∈ I ^ e)
    (h : α ^ e * c = ι x) : c ∈ chartSubring ι I α :=
  chartSubset_subset_chartSubring ι I α ⟨e, x, hx, h⟩

def chartSubringOfMem (ι : A →+* C) (I : Ideal A) (a : A) (ha : a ∈ I) : Subring C where
  carrier := chartSubset ι I (ι a)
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
  · intro h
    exact (Subring.closure_le (t := chartSubringOfMem ι I a ha)).mpr (fun _ hx ↦ hx) h
  · rintro ⟨e, x, hx, h⟩
    exact mem_chartSubring_of_pow_mul_eq ι I (ι a) e x hx h

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
