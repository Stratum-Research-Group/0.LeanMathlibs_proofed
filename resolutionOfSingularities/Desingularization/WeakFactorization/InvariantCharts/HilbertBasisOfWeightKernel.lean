import Mathlib
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts

variable {ι : Type*} [Fintype ι]

def weightKernel (w : ι → ℤ) : AddSubmonoid (ι → ℕ) where
  carrier := {m | ∑ i, w i * (m i : ℤ) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib] at *
    rw [ha, hb, add_zero]

theorem mem_weightKernel_iff {w : ι → ℤ} {m : ι → ℕ} : m ∈ weightKernel w ↔ ∑ i, w i * (m i : ℤ) = 0 := by
  exact Iff.rfl

theorem sub_mem_weightKernel {w : ι → ℤ} {a m : ι → ℕ} (ha : a ∈ weightKernel w) (hm : m ∈ weightKernel w) (hle : a ≤ m) :
    m - a ∈ weightKernel w := by
  rw [mem_weightKernel_iff] at ha hm ⊢
  have hcast : ∀ i, (((m - a) i : ℕ) : ℤ) = (m i : ℤ) - (a i : ℤ) := fun i => by
    rw [Pi.sub_apply, Nat.cast_sub (hle i)]
  simp_rw [hcast, mul_sub, Finset.sum_sub_distrib, hm, ha, sub_zero]

def hilbertBasis (w : ι → ℤ) : Set (ι → ℕ) := {m | m ∈ weightKernel w ∧ m ≠ 0 ∧ ∀ m' ∈ weightKernel w, m' ≠ 0 → m' ≤ m → m' = m}

theorem hilbertBasis_finite (w : ι → ℤ) : (hilbertBasis w).Finite := by
  have hanti : IsAntichain (· ≤ ·) (hilbertBasis w) := by
    intro a ha b hb hab hle
    exact hab (hb.2.2 a ha.1 ha.2.1 hle)
  exact WellQuasiOrderedLE.finite_of_isAntichain hanti

def entrySum (m : ι → ℕ) : ℕ := ∑ i, m i

theorem entrySum_add (a b : ι → ℕ) : entrySum (a + b) = entrySum a + entrySum b := by
  simp only [entrySum, Pi.add_apply, Finset.sum_add_distrib]

theorem entrySum_pos {m : ι → ℕ} (h : m ≠ 0) : 0 < entrySum m := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i))

theorem entrySum_sub_add {a m : ι → ℕ} (hle : a ≤ m) : entrySum (m - a) + entrySum a = entrySum m := by
  rw [← entrySum_add, tsub_add_cancel_of_le hle]

theorem mem_closure_hilbertBasis (w : ι → ℤ) : ∀ m ∈ weightKernel w, m ∈ AddSubmonoid.closure (hilbertBasis w) := by
  suffices H : ∀ n, ∀ m ∈ weightKernel w, entrySum m = n →
      m ∈ AddSubmonoid.closure (hilbertBasis w) from fun m hm => H _ m hm rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm hn
    by_cases h0 : m = 0
    · subst h0
      exact AddSubmonoid.zero_mem _
    obtain ⟨a, ⟨haK, ha0, ham⟩, hmin⟩ :=
      (wellFounded_lt (α := ι → ℕ)).has_min {a | a ∈ weightKernel w ∧ a ≠ 0 ∧ a ≤ m}
        ⟨m, hm, h0, le_rfl⟩
    have haB : a ∈ hilbertBasis w := by
      refine ⟨haK, ha0, fun m' hm'K hm'0 hm'a => ?_⟩
      by_contra hne
      exact hmin m' ⟨hm'K, hm'0, hm'a.trans ham⟩ (lt_of_le_of_ne hm'a hne)
    have hlt : entrySum (m - a) < n := by
      have h1 := entrySum_sub_add ham
      have h2 := entrySum_pos ha0
      omega
    have hc := ih _ hlt (m - a) (sub_mem_weightKernel haK hm ham) rfl
    rw [← tsub_add_cancel_of_le ham]
    exact AddSubmonoid.add_mem _ hc (AddSubmonoid.subset_closure haB)

end Desingularization.WeakFactorization.InvariantCharts
