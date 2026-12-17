import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ReducibilityConditions
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.RootContinuityEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_intCast_le_one (n : ℤ) : w (n : Ω) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · push_cast; exact valuation_natCast_le_one w m
  · push_cast; rw [Valuation.map_neg]; exact valuation_natCast_le_one w m

theorem valuation_natCast_eq_one {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1) {n : ℕ} (hn : ¬ p ∣ n) : w (n : Ω) = 1 := by
  refine le_antisymm (valuation_natCast_le_one w n) ?_
  by_contra hlt
  push Not at hlt
  have hc : IsCoprime (n : ℤ) (p : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn).symm
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (a : Ω) * n + (b : Ω) * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Ω) hab
  have h2 : w ((a : Ω) * n + (b : Ω) * p) < 1 := by
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (valuation_intCast_le_one w a)).trans_lt hlt
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (valuation_intCast_le_one w b)).trans_lt hp1
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

theorem valuation_natCast_le_residueChar {p n : ℕ} (hn : p ∣ n) : w (n : Ω) ≤ w (p : Ω) := by
  obtain ⟨m, rfl⟩ := hn
  push_cast; rw [map_mul]; exact mul_le_of_le_one_right zero_le (valuation_natCast_le_one w m)

theorem not_dvd_choose {p : ℕ} [Fact p.Prime] (j : ℕ) {m' : ℕ} (hm' : ¬ p ∣ m') :
    ¬ p ∣ (p ^ j * m').choose (p ^ j) := by
  intro h
  have e := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.RootContinuity.chosen_root_eq (k := ZMod p) p j m'
  rw [(CharP.cast_eq_zero_iff (ZMod p) p _).2 h] at e
  exact hm' ((CharP.cast_eq_zero_iff (ZMod p) p _).1 e.symm)

theorem valuation_add_pow_sub_le {p : ℕ} (hp : p.Prime) (x y : Ω) (j : ℕ) {R : ℝ≥0} (hx : w x ≤ R) (hy : w y ≤ R) :
    w ((x + y) ^ p ^ j - (x ^ p ^ j + y ^ p ^ j)) ≤ w (p : Ω) * R ^ p ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have e : (x + y) ^ p ^ j - (x ^ p ^ j + y ^ p ^ j) =
      ∑ i ∈ Finset.Ioo 0 (p ^ j), x ^ i * y ^ (p ^ j - i) * ((p ^ j).choose i : Ω) := by
    rw [add_pow, Finset.range_eq_Ico, Finset.sum_Ico_succ_top (Nat.zero_le _),
      Finset.sum_eq_sum_Ico_succ_bot hq]
    have : Finset.Ico (0 + 1) (p ^ j) = Finset.Ioo 0 (p ^ j) := by ext i; simp [Nat.succ_le_iff]
    rw [this]; simp; ring
  rw [e]
  refine Valuation.map_sum_le w fun i hi => ?_
  obtain ⟨hi0, hiq⟩ := Finset.mem_Ioo.1 hi
  have hdvd : p ∣ (p ^ j).choose i := hp.dvd_choose_pow hi0.ne' hiq.ne
  rw [map_mul, map_mul, map_pow, map_pow, mul_comm]
  refine mul_le_mul' (valuation_natCast_le_residueChar w hdvd) ?_
  calc w x ^ i * w y ^ (p ^ j - i) ≤ R ^ i * R ^ (p ^ j - i) := by gcongr
    _ = R ^ p ^ j := by rw [← pow_add, Nat.add_sub_cancel' hiq.le]

theorem valuation_sub_pow_sub_le {p : ℕ} (hp : p.Prime) (x y : Ω) {j : ℕ} (hj : 0 < j) {R : ℝ≥0} (hx : w x ≤ R) (hy : w y ≤ R) :
    w ((x - y) ^ p ^ j - (x ^ p ^ j - y ^ p ^ j)) ≤ w (p : Ω) * R ^ p ^ j := by
  have h1 := valuation_add_pow_sub_le w hp x (-y) j hx (by rwa [Valuation.map_neg])
  rw [← sub_eq_add_neg] at h1
  have e : (x - y) ^ p ^ j - (x ^ p ^ j - y ^ p ^ j) =
      ((x - y) ^ p ^ j - (x ^ p ^ j + (-y) ^ p ^ j)) + ((-y) ^ p ^ j + y ^ p ^ j) := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le h1 ?_)
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have : Even (2 ^ j) := (Nat.even_pow.2 ⟨even_two, hj.ne'⟩)
    rw [this.neg_pow, ← two_mul, map_mul, map_pow]
    push_cast
    gcongr
  · rw [(hodd.pow).neg_pow, neg_add_cancel, map_zero]; exact zero_le

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

theorem bound_mono {p : ℕ} (hp : p.Prime) {ϑ ρ : ℝ≥0} {E : IntermediateField k Ω} {U c : Ω} {i j : ℕ} (hij : i ≤ j)
    (hρ : ρ ≤ w (U - c)) (h : IsAdmissible w p ϑ ρ E U c j) : IsAdmissible w p ϑ ρ E U c i := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  have hle : p ^ i ≤ p ^ j := Nat.pow_le_pow_right hp.pos hij
  have hρ0 : 0 < ρ := by
    rcases eq_or_ne ρ 0 with rfl | h0
    · rw [zero_pow (pow_pos hp.pos j).ne', mul_zero] at h2; exact absurd h2 (not_lt.2 zero_le)
    · exact pos_iff_ne_zero.2 h0
  have hd : 0 < ρ ^ (p ^ j - p ^ i) := pow_pos hρ0 _
  refine lt_of_mul_lt_mul_right (a := ρ ^ (p ^ j - p ^ i)) ?_ zero_le
  calc w (p : Ω) * w (U - c) ^ p ^ i * ρ ^ (p ^ j - p ^ i)
      ≤ w (p : Ω) * w (U - c) ^ p ^ i * w (U - c) ^ (p ^ j - p ^ i) := by gcongr
    _ = w (p : Ω) * w (U - c) ^ p ^ j := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
    _ < ϑ * ρ ^ p ^ j := h2
    _ = ϑ * ρ ^ p ^ i * ρ ^ (p ^ j - p ^ i) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
