import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction

theorem bracket_eq {Ω : Type*} [CommRing Ω] {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (e : Ω) :
    ∃ n0 : ℤ, e ^ p ^ j + (-e) ^ p ^ j = (n0 : Ω) * ((p : Ω) * e ^ p ^ j) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · refine ⟨1, ?_⟩
    rw [Even.neg_pow (Nat.even_pow.2 ⟨even_two, hj.ne'⟩)]
    push_cast
    ring
  · refine ⟨0, ?_⟩
    rw [Odd.neg_pow hodd.pow]
    simp

theorem comp_eq_id {Ω : Type*} [CommRing Ω] {p j : ℕ} (hp : p.Prime) (hj : 0 < j) (u e a : Ω) :
    ∃ n : ℕ → ℤ, (u + e) ^ p ^ j - a = (u ^ p ^ j - (a + (-e) ^ p ^ j)) +
      ∑ i ∈ Finset.range (p ^ j), (n i : Ω) * ((p : Ω) * u ^ i * e ^ (p ^ j - i)) := by
  obtain ⟨n0, hn0⟩ := bracket_eq hp hj e
  obtain ⟨q', hq'⟩ : ∃ q', p ^ j = q' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (pow_pos hp.pos j).ne'
  refine ⟨fun i => if i = 0 then n0 else (((p ^ j).choose i / p : ℕ) : ℤ), ?_⟩
  have hch : ∀ m ∈ Finset.range q', (((p ^ j).choose (m + 1) : ℕ) : Ω) =
      (p : Ω) * (((p ^ j).choose (m + 1) / p : ℕ) : Ω) := by
    intro m hm
    have hd : p ∣ (p ^ j).choose (m + 1) := hp.dvd_choose_pow (Nat.succ_ne_zero m) (by
      have := Finset.mem_range.1 hm
      omega)
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
  rw [add_pow, Finset.sum_range_succ]
  conv_lhs => rw [hq', Finset.sum_range_succ', ← hq']
  conv_rhs => rw [hq', Finset.sum_range_succ', ← hq']
  have h1 : ∑ m ∈ Finset.range q', u ^ (m + 1) * e ^ (p ^ j - (m + 1)) *
        (((p ^ j).choose (m + 1) : ℕ) : Ω) =
      ∑ m ∈ Finset.range q',
        (((if m + 1 = 0 then n0 else (((p ^ j).choose (m + 1) / p : ℕ) : ℤ)) : ℤ) : Ω) *
        ((p : Ω) * u ^ (m + 1) * e ^ (p ^ j - (m + 1))) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hch m hm, if_neg (Nat.succ_ne_zero m), Int.cast_natCast]
    ring
  rw [h1]
  simp only [if_true, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_self,
    Nat.choose_self, mul_one, one_mul]
  linear_combination hn0

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction
