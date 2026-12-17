import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartSubring
open AlgebraicGeometry CategoryTheory Polynomial

universe u

section

section

variable {B : Type u} [CommRing B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.pow_mul_equation_eq_scaled (s x : B) (n : ℕ) (c : ℕ → B) :
    s ^ n * (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) =
      (s * x) ^ n + ∑ i ∈ Finset.range n, (s ^ (n - i) * c (n - i)) * (s * x) ^ i := by
  rw [mul_add, Finset.mul_sum, mul_pow]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := (Finset.mem_range.mp hi).le
  calc s ^ n * (c (n - i) * x ^ i) = s ^ (n - i + i) * (c (n - i) * x ^ i) := by
        rw [Nat.sub_add_cancel hi']
    _ = _ := by ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.map_monic_equation {B' : Type u} [CommRing B'] (f : B →+* B') (x : B) (n : ℕ) (c : ℕ → B) :
    f (x ^ n + ∑ i ∈ Finset.range n, c (n - i) * x ^ i) =
      f x ^ n + ∑ i ∈ Finset.range n, f (c (n - i)) * f x ^ i := by
  simp [map_add, map_sum, map_mul, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegralOverIdeal_of_mem {L : Ideal B} {x : B} (hx : x ∈ L) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal L x := by
  classical
  refine ⟨1, fun i ↦ if i = 1 then -x else 0, fun i ↦ ?_, ?_⟩
  · by_cases h : i = 1
    · subst h
      simp only [if_true, pow_one]
      exact L.neg_mem hx
    · simp only [h, if_false]
      exact Submodule.zero_mem _
  · simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isIntegralOverIdeal_mul_pow {L : Ideal B} {y t : B} {e d : ℕ} (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (L ^ e) y) (ht : t ∈ L) (hed : e ≤ d) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (L ^ d) (y * t ^ (d - e)) := by
  obtain ⟨n, c, hc, h⟩ := hy
  refine ⟨n, fun k ↦ (t ^ (d - e)) ^ k * c k, fun k ↦ ?_, ?_⟩
  · have h1 : (t ^ (d - e)) ^ k ∈ (L ^ (d - e)) ^ k := Ideal.pow_mem_pow (Ideal.pow_mem_pow ht _) k
    have h2 := Ideal.mul_mem_mul h1 (hc k)
    rwa [← mul_pow, ← pow_add, Nat.sub_add_cancel hed] at h2
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.pow_mul_equation_eq_scaled (t ^ (d - e)) y n c
    rw [h, mul_zero] at this
    rw [mul_comm y]
    exact this.symm

end

section

variable {A C : Type u} [CommRing A] [CommRing C]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringGenerators (ι : A →+* C) (I : Ideal A) (α : C) : Set C :=
  {c | ∃ (e : ℕ) (x : A), x ∈ I ^ e ∧ α ^ e * c = ι x}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring (ι : A →+* C) (I : Ideal A) (α : C) : Subring C :=
  Subring.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringGenerators ι I α)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringGenerators_subset (ι : A →+* C) (I : Ideal A) (α : C) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringGenerators ι I α ⊆ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring ι I α : Set C) :=
  Subring.subset_closure

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_chartSubring_of (ι : A →+* C) (I : Ideal A) (α : C) {c : C} (e : ℕ) (x : A) (hx : x ∈ I ^ e)
    (h : α ^ e * c = ι x) : c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring ι I α :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringGenerators_subset ι I α ⟨e, x, hx, h⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringOfMem (ι : A →+* C) (I : Ideal A) (a : A) (ha : a ∈ I) : Subring C where
  carrier := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringGenerators ι I (ι a)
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_chartSubring_iff (ι : A →+* C) (I : Ideal A) (a : A) (ha : a ∈ I) (c : C) :
    c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubring ι I (ι a) ↔ ∃ (e : ℕ) (x : A), x ∈ I ^ e ∧ ι a ^ e * c = ι x := by
  constructor
  · intro h
    exact (Subring.closure_le (t := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chartSubringOfMem ι I a ha)).mpr (fun _ hx ↦ hx) h
  · rintro ⟨e, x, hx, h⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_chartSubring_of ι I (ι a) e x hx h

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartSubring
