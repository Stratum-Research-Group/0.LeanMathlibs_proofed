import Mathlib
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

theorem valuation_natCast_le_one (m : ℕ) : v (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_intCast_le_one (m : ℤ) : v (m : K) ≤ 1 := by
  cases m with
  | ofNat m => simpa using valuation_natCast_le_one v m
  | negSucc m =>
    rw [Int.cast_negSucc, Valuation.map_neg]
    exact valuation_natCast_le_one v _

variable {v}

theorem valuation_intCast_eq_one {p : ℕ} (hp : p.Prime) (hv : v (p : K) < 1) {z : ℤ} (hz : ¬ (p : ℤ) ∣ z) :
    v (z : K) = 1 := by
  refine le_antisymm (valuation_intCast_le_one v z) ?_
  have hc : IsCoprime (p : ℤ) z := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hz
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (a : K) * (p : K) + (b : K) * (z : K) = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hab
  by_contra hlt
  rw [not_le] at hlt
  have h2 : v ((a : K) * (p : K) + (b : K) * (z : K)) < 1 := by
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valuation_intCast_le_one v a)) hv
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valuation_intCast_le_one v b)) hlt
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem valuation_sub_eq_one {p : ℕ} (hp : p.Prime) (hv : v (p : K) < 1) {a b : ℕ} (ha : a < p) (hb : b < p)
    (hab : a ≠ b) : v ((a : K) - (b : K)) = 1 := by
  have : ((a : K) - (b : K)) = (((a : ℤ) - (b : ℤ) : ℤ) : K) := by push_cast; ring
  rw [this]
  refine valuation_intCast_eq_one hp hv fun hd => hab ?_
  have h1 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

theorem valuation_pow_prime_sub_self {p : ℕ} (hp : p.Prime) (a : ℕ) : v ((a : K) ^ p - (a : K)) ≤ v (p : K) := by
  haveI := Fact.mk hp
  have hd : (p : ℤ) ∣ (a : ℤ) ^ p - (a : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, sub_self]
  obtain ⟨c, hc⟩ := hd
  have : (a : K) ^ p - (a : K) = (p : K) * (c : K) := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hc
  rw [this, map_mul]
  exact mul_le_of_le_one_right zero_le (valuation_intCast_le_one v c)

theorem valuation_add_pow_sub {p : ℕ} (hp : p.Prime) {a b : K} {M : ℝ≥0} (ha : v a ≤ M) (hb : v b ≤ M) :
    v ((a + b) ^ p - (a ^ p + b ^ p)) ≤ v (p : K) * M ^ p := by
  rw [add_pow_prime_eq' hp, add_sub_cancel_left, map_mul]
  gcongr
  refine v.map_sum_le fun i hi => ?_
  rw [Finset.mem_Ioo] at hi
  rw [map_mul, map_mul, map_pow, map_pow]
  calc v a ^ i * v b ^ (p - i) * v ((p.choose i / p : ℕ) : K) ≤ M ^ i * M ^ (p - i) * 1 := by
        gcongr
        exact valuation_natCast_le_one v _
    _ = M ^ p := by rw [mul_one, ← pow_add]; congr 1; omega

theorem valuation_sum_pow_sub {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (z : ι → K) {M : ℝ≥0}
    (h : ∀ a ∈ s, v (z a) ≤ M) : v ((∑ a ∈ s, z a) ^ p - ∑ a ∈ s, z a ^ p) ≤ v (p : K) * M ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 : v (∑ a ∈ s, z a) ≤ M := v.map_sum_le fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := valuation_add_pow_sub hp (h a (Finset.mem_insert_self a s)) h1
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have : (z a + ∑ a ∈ s, z a) ^ p - (z a ^ p + ∑ a ∈ s, z a ^ p) =
        ((z a + ∑ a ∈ s, z a) ^ p - (z a ^ p + (∑ a ∈ s, z a) ^ p)) +
          ((∑ a ∈ s, z a) ^ p - ∑ a ∈ s, z a ^ p) := by ring
    rw [this]
    exact (v.map_add _ _).trans (max_le h2 h3)

theorem valuation_sum_pow_sub_of_valuation_sub_eq_one {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (z : ι → K) {m : ℝ≥0}
    (h : ∀ a ∈ s, v (z a) ^ p ≤ m) : v ((∑ a ∈ s, z a) ^ p - ∑ a ∈ s, z a ^ p) ≤ v (p : K) * m := by
  refine (valuation_sum_pow_sub hp s z (M := s.sup fun a => v (z a)) fun a ha =>
    Finset.le_sup (f := fun a => v (z a)) ha).trans ?_
  gcongr
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [hp.ne_zero]
  · obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup s hs fun a => v (z a)
    rw [hsup]
    exact h a ha

theorem valuation_pow_sub_pow {p : ℕ} (hp : p.Prime) {a b : K} {ρ : ℝ≥0} (hb : v b ≤ 1)
    (hρ1 : ρ ≤ 1) (hpρ : v (p : K) ≤ ρ) (hab : v (a - b) ≤ ρ) : v (a ^ p - b ^ p) ≤ ρ := by
  have h1 := valuation_add_pow_sub hp (M := 1) (hab.trans hρ1) hb
  rw [sub_add_cancel, one_pow, mul_one] at h1
  have : a ^ p - b ^ p = (a ^ p - ((a - b) ^ p + b ^ p)) + (a - b) ^ p := by ring
  rw [this]
  refine (v.map_add _ _).trans (max_le (h1.trans hpρ) ?_)
  rw [map_pow]
  exact (pow_le_of_le_one zero_le (hab.trans hρ1) hp.ne_zero).trans hab

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
