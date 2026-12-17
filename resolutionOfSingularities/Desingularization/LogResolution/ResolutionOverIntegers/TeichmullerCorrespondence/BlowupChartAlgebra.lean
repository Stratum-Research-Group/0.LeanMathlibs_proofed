import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def blowupChartAlgebra (A : Subalgebra k K) (I : Submodule A K) (s : K) (hs : s ∈ I) : Subalgebra k K where
  carrier := {x | ∃ e : ℕ, x * s ^ e ∈ I ^ e}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    have h1 : x * y * s ^ (e + f) = (x * s ^ e) * (y * s ^ f) := by ring
    rw [h1, pow_add]; exact Submodule.mul_mem_mul he hf
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    have h1 : (x + y) * s ^ (e + f) = (x * s ^ e) * s ^ f + (y * s ^ f) * s ^ e := by ring
    rw [h1, pow_add]
    refine add_mem (Submodule.mul_mem_mul he (Submodule.pow_mem_pow _ hs f)) ?_
    rw [mul_comm (I ^ e)]
    exact Submodule.mul_mem_mul hf (Submodule.pow_mem_pow _ hs e)
  algebraMap_mem' := by
    intro c
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_zero, mul_one]
    exact Submodule.mem_one.2 ⟨⟨algebraMap k K c, A.algebraMap_mem c⟩, rfl⟩

theorem mul_pow_mem_pow_of_le (A : Subalgebra k K) (I : Submodule A K) {s x : K} (hs : s ∈ I) {e E : ℕ}
    (he : x * s ^ e ∈ I ^ e) (hle : e ≤ E) : x * s ^ E ∈ I ^ E := by
  have h1 : x * s ^ E = (x * s ^ e) * s ^ (E - e) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  have h2 : I ^ E = I ^ e * I ^ (E - e) := by rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [h1, h2]; exact Submodule.mul_mem_mul he (Submodule.pow_mem_pow _ hs _)

theorem adjoin_le_blowupChartAlgebra (A : Subalgebra k K) (T : Set K) {s : K} (hs : s ∈ T) (hs0 : s ≠ 0) :
    Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' T) ≤
      blowupChartAlgebra A (Submodule.span A T) s (Submodule.subset_span hs) := by
  refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
  · intro x hx
    refine ⟨0, ?_⟩
    rw [pow_zero, pow_zero, mul_one]
    exact Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨1, ?_⟩
    rw [pow_one, pow_one, div_mul_cancel₀ t hs0]
    exact Submodule.subset_span ht

theorem exists_mul_pow_mem_idealIntegralClosure_of_isIntegral (A : Subalgebra k K) (T : Set K) {s b : K} (hs : s ∈ T) (hs0 : s ≠ 0)
    (hb : IsIntegral (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' T)) b) :
    ∃ E : ℕ, b * s ^ E ∈ idealIntegralClosure A ((Submodule.span A T ^ E : Submodule A K) : Set K) := by
  set D := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' T) with hD
  set I := Submodule.span A T with hI
  have hsI : s ∈ I := Submodule.subset_span hs
  have hDP := adjoin_le_blowupChartAlgebra A T hs hs0
  obtain ⟨p, hmon, hev⟩ := hb
  set n := p.natDegree with hn
  have hch : ∀ i, ∃ e : ℕ, ((p.coeff i : D) : K) * s ^ e ∈ I ^ e := fun i => hDP (p.coeff i).2
  choose e he using hch
  set E := ∑ i ∈ Finset.range (n + 1), e i with hE
  have hcE : ∀ i, i ≤ n → ((p.coeff i : D) : K) * s ^ E ∈ I ^ E := fun i hi =>
    mul_pow_mem_pow_of_le A I hsI (he i) (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h1 : p = 1 := hmon.natDegree_eq_zero.1 h
      rw [h1, Polynomial.eval₂_one] at hev
      exact one_ne_zero hev
    · exact h
  have hev' : ∑ i ∈ Finset.range n, ((p.coeff i : D) : K) * b ^ i + b ^ n = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← hn, hmon.coeff_natDegree] at hev
    simpa using hev
  refine ⟨E, n, fun j => ((p.coeff (n - j) : D) : K) * s ^ (E * j), hn0, ?_, ?_⟩
  · intro j
    rw [Submodule.span_eq]
    rcases j with _ | m
    · have hc1 : ((p.coeff n : D) : K) = 1 := by rw [hn, hmon.coeff_natDegree]; rfl
      show ((p.coeff (n - 0) : D) : K) * s ^ (E * 0) ∈ (I ^ E) ^ 0
      simp only [Nat.sub_zero, mul_zero, pow_zero, mul_one, hc1]
      exact Submodule.mem_one.2 ⟨1, map_one _⟩
    · have h1 : ((p.coeff (n - (m + 1)) : D) : K) * s ^ (E * (m + 1)) =
          (((p.coeff (n - (m + 1)) : D) : K) * s ^ E) * (s ^ E) ^ m := by ring
      show ((p.coeff (n - (m + 1)) : D) : K) * s ^ (E * (m + 1)) ∈ (I ^ E) ^ (m + 1)
      rw [h1, pow_succ']
      exact Submodule.mul_mem_mul (hcE _ (Nat.sub_le _ _))
        (Submodule.pow_mem_pow _ (Submodule.pow_mem_pow _ hsI E) m)
  · have key : ∀ i ∈ Finset.range n, ((p.coeff (n - (n - i)) : D) : K) * s ^ (E * (n - i)) * (b * s ^ E) ^ i =
        s ^ (E * n) * (((p.coeff i : D) : K) * b ^ i) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [Nat.sub_sub_self hi'.le, mul_pow, ← pow_mul]
      have h2 : E * n = E * (n - i) + E * i := by rw [← mul_add, Nat.sub_add_cancel hi'.le]
      rw [h2, pow_add]; ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← pow_mul]
    linear_combination s ^ (E * n) * hev'

theorem toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by rw [pow_zero, pow_zero]; exact w.one
  | n + 1 => by rw [pow_succ, pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n]

theorem toFun_eq_one_of_isUnitIn {w : LocalSeminorm k K} {R : Subalgebra k K} (c : w.IsCentredAt R) {x : K} (hu : IsUnitIn R x) : w.v x = 1 :=
  le_antisymm (c.2 x hu.1).1 (not_lt.1 fun h => ((c.2 x hu.1).2.1 h) hu)

theorem isUnitIn_of_isCentredAt_of_not_lt_one {w : LocalSeminorm k K} {R : Subalgebra k K} (c : w.IsCentredAt R) {x : K} (hx : x ∈ R) (h : ¬ w.v x < 1) :
    IsUnitIn R x := by
  by_contra hn; exact h ((c.2 x hx).2.2 hn)

theorem isUnitIn_of_inv_mem {R : Subalgebra k K} {x : K} (hx : x ∈ R) (hx0 : x ≠ 0) (hi : x⁻¹ ∈ R) : IsUnitIn R x := ⟨hx, hx0, hi⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion
