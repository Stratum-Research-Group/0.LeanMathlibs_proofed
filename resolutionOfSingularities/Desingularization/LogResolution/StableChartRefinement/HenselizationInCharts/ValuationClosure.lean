import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure
open Desingularization.LogResolution.ThickLocalUniformization

universe u

def valuationClosure {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (X : Set Ω) : Set Ω :=
  {a | ∀ ε : ℝ≥0, 0 < ε → ∃ x ∈ X, w (a - x) < ε}

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def TendsTo (x : ℕ → Ω) (a : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (x n - a) < ε

variable {w}

theorem eq_of_forall_sub_lt {a b : Ω} (h : ∀ ε : ℝ≥0, 0 < ε → w (a - b) < ε) : a = b := by
  by_contra hne
  have h0 : 0 < w (a - b) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact sub_ne_zero.2 hne
  exact lt_irrefl _ (h _ h0)

theorem TendsTo.unique {x : ℕ → Ω} {a b : Ω} (ha : TendsTo w x a) (hb : TendsTo w x b) : a = b := by
  apply eq_of_forall_sub_lt; intro ε hε
  obtain ⟨N1, h1⟩ := ha ε hε
  obtain ⟨N2, h2⟩ := hb ε hε
  have e : a - b = (x (max N1 N2) - b) - (x (max N1 N2) - a) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (h2 _ (le_max_right _ _)) (h1 _ (le_max_left _ _)))

theorem TendsTo.const (a : Ω) : TendsTo w (fun _ => a) a := fun ε hε => ⟨0, fun n _ => by simpa using hε⟩

theorem TendsTo.add {x y : ℕ → Ω} {a b : Ω} (ha : TendsTo w x a) (hb : TendsTo w y b) :
    TendsTo w (fun n => x n + y n) (a + b) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := ha ε hε
  obtain ⟨N2, h2⟩ := hb ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : x n + y n - (a + b) = (x n - a) + (y n - b) := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (h1 _ (le_trans (le_max_left _ _) hn)) (h2 _ (le_trans (le_max_right _ _) hn)))

theorem TendsTo.mul {x y : ℕ → Ω} {a b : Ω} (ha : TendsTo w x a) (hb : TendsTo w y b)
    (hx : ∀ n, w (x n) ≤ 1) (hb1 : w b ≤ 1) : TendsTo w (fun n => x n * y n) (a * b) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := ha ε hε
  obtain ⟨N2, h2⟩ := hb ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : x n * y n - a * b = x n * (y n - b) + (x n - a) * b := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [Valuation.map_mul]
    calc w (x n) * w (y n - b) ≤ 1 * w (y n - b) := mul_le_mul_of_nonneg_right (hx n) (by positivity)
      _ < ε := by rw [one_mul]; exact h2 _ (le_trans (le_max_right _ _) hn)
  · rw [Valuation.map_mul]
    calc w (x n - a) * w b ≤ w (x n - a) * 1 := mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ < ε := by rw [mul_one]; exact h1 _ (le_trans (le_max_left _ _) hn)

theorem TendsTo.const_mul {x : ℕ → Ω} {a : Ω} (ha : TendsTo w x a) (c : Ω) (hc : w c ≤ 1) :
    TendsTo w (fun n => c * x n) (c * a) := by
  intro ε hε
  obtain ⟨N, h⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [← mul_sub, Valuation.map_mul]
  calc w c * w (x n - a) ≤ 1 * w (x n - a) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ < ε := by rw [one_mul]; exact h n hn

theorem TendsTo.sum {ι : Type*} (s : Finset ι) {x : ι → ℕ → Ω} {a : ι → Ω}
    (h : ∀ k ∈ s, TendsTo w (x k) (a k)) : TendsTo w (fun n => ∑ k ∈ s, x k n) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TendsTo.const (w := w) (0 : Ω)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self _ _)).add (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

theorem TendsTo.zero_iff {x : ℕ → Ω} : TendsTo w x 0 ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, w (x n) < ε := by
  simp [TendsTo]

theorem map_sum_lt {ι : Type*} (s : Finset ι) (f : ι → Ω) {ε : ℝ≥0} (hε : 0 < ε)
    (h : ∀ k ∈ s, w (f k) < ε) : w (∑ k ∈ s, f k) < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (h k (Finset.mem_insert_self _ _)) (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk')))

theorem exists_tendsTo_partialSum_of_tendsTo_zero (hc : IsCompleteValuation w) (y : ℕ → Ω) (hy : TendsTo w y 0) :
    ∃ a, TendsTo w (fun n => ∑ k ∈ Finset.range n, y k) a := by
  rw [TendsTo.zero_iff] at hy
  have key : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, ∀ d : ℕ,
      w (∑ k ∈ Finset.range (n + d), y k - ∑ k ∈ Finset.range n, y k) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hy ε hε
    refine ⟨N, fun n hn d => ?_⟩
    rw [Finset.sum_range_add, add_sub_cancel_left]
    exact map_sum_lt _ _ hε fun k _ => hN _ (by omega)
  obtain ⟨a, ha⟩ := hc (fun n => ∑ k ∈ Finset.range n, y k) (by
    intro ε hε
    obtain ⟨N, hN⟩ := key ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total n m with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hN n hn d
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Valuation.map_sub_swap]
      exact hN m hm d)
  exact ⟨a, ha⟩

theorem mem_valuationClosure_of_tendsTo {X : Set Ω} {x : ℕ → Ω} {a : Ω} (hx : ∀ n, x n ∈ X) (h : TendsTo w x a) :
    a ∈ valuationClosure w X := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨x N, hx N, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩

theorem mem_valuationClosure_of_mem_valuationClosure_valuationClosure {X : Set Ω} {a : Ω} (ha : a ∈ valuationClosure w (valuationClosure w X)) : a ∈ valuationClosure w X := by
  intro ε hε
  obtain ⟨b, hb, h1⟩ := ha ε hε
  obtain ⟨x, hx, h2⟩ := hb ε hε
  refine ⟨x, hx, ?_⟩
  rw [show a - x = (a - b) + (b - x) by ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem mem_valuationClosure_of_mem {X : Set Ω} {a : Ω} (ha : a ∈ X) : a ∈ valuationClosure w X :=
  fun ε hε => ⟨a, ha, by simpa using hε⟩

theorem exists_tendsTo_of_mem_valuationClosure {X : Set Ω} {a : Ω} (ha : a ∈ valuationClosure w X) :
    ∃ x : ℕ → Ω, (∀ n, x n ∈ X) ∧ TendsTo w x a := by
  have h2 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  choose x hx hxa using fun n : ℕ => ha ((1 / 2) ^ n) (pow_pos h2 n)
  refine ⟨x, hx, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ≥0) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  rw [Valuation.map_sub_swap]
  exact lt_of_lt_of_le (hxa n) (le_trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hn) hN.le)

theorem le_one_of_mem_valuationClosure {X : Set Ω} (hX : ∀ x ∈ X, w x ≤ 1) {a : Ω} (ha : a ∈ valuationClosure w X) : w a ≤ 1 := by
  obtain ⟨x, hx, h⟩ := ha 1 one_pos
  calc w a = w ((a - x) + x) := by rw [sub_add_cancel]
    _ ≤ max (w (a - x)) (w x) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h.le (hX x hx)

def closureSubring (A : Subring Ω) (hA : ∀ a ∈ A, w a ≤ 1) : Subring Ω where
  carrier := valuationClosure w (A : Set Ω)
  zero_mem' := mem_valuationClosure_of_mem A.zero_mem
  one_mem' := mem_valuationClosure_of_mem A.one_mem
  add_mem' := by
    intro a b ha hb ε hε
    obtain ⟨x, hx, h1⟩ := ha ε hε
    obtain ⟨y, hy, h2⟩ := hb ε hε
    refine ⟨x + y, A.add_mem hx hy, ?_⟩
    rw [show a + b - (x + y) = (a - x) + (b - y) by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)
  mul_mem' := by
    intro a b ha hb ε hε
    have ha1 := le_one_of_mem_valuationClosure hA ha
    obtain ⟨x, hx, h1⟩ := ha ε hε
    obtain ⟨y, hy, h2⟩ := hb ε hε
    refine ⟨x * y, A.mul_mem hx hy, ?_⟩
    rw [show a * b - x * y = a * (b - y) + (a - x) * y by ring]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_mul]
      calc w a * w (b - y) ≤ 1 * w (b - y) := mul_le_mul_of_nonneg_right ha1 (by positivity)
        _ < ε := by rw [one_mul]; exact h2
    · rw [Valuation.map_mul]
      calc w (a - x) * w y ≤ w (a - x) * 1 := mul_le_mul_of_nonneg_left (hA y hy) (by positivity)
        _ < ε := by rw [mul_one]; exact h1
  neg_mem' := by
    intro a ha ε hε
    obtain ⟨x, hx, h⟩ := ha ε hε
    exact ⟨-x, A.neg_mem hx, by rw [show -a - -x = -(a - x) by ring, Valuation.map_neg]; exact h⟩

def closureSubalgebra (k₀ : Subfield Ω) (A : Subring Ω) (hA : ∀ a ∈ A, w a ≤ 1)
    (hk : ∀ a : k₀, (a : Ω) ∈ valuationClosure w (A : Set Ω)) : Subalgebra k₀ Ω :=
  { closureSubring A hA with algebraMap_mem' := fun a => hk a }

theorem coe_closureSubalgebra (k₀ : Subfield Ω) (A : Subring Ω) (hA : ∀ a ∈ A, w a ≤ 1)
    (hk : ∀ a : k₀, (a : Ω) ∈ valuationClosure w (A : Set Ω)) : ((closureSubalgebra k₀ A hA hk : Subalgebra k₀ Ω) : Set Ω) = valuationClosure w (A : Set Ω) :=
  rfl

end

end Desingularization.LogResolution.ThickLocalUniformization.ValuationClosure
