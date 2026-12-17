import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ReducibilityConditions
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.HenselizationClosure
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem norm_natCast_le_one (m : ℕ) : w (m : Ω) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ]; exact w.map_add_le ih (by simp)

theorem valuation_choose_le {p : ℕ} (hp : p.Prime) (j i : ℕ) (h0 : i ≠ 0) (hi : i ≠ p ^ j) :
    w (((p ^ j).choose i : ℕ) : Ω) ≤ w (p : Ω) := by
  obtain ⟨m, hm⟩ := hp.dvd_choose_pow h0 hi
  rw [hm, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right' (norm_natCast_le_one w m)

theorem valuation_add_pow_le_of_forall_le (q' : ℕ) (x y : Ω) (M κ : ℝ≥0)
    (hch : ∀ i < q', w (((q' + 1).choose (i + 1) : ℕ) : Ω) ≤ κ) (hx : w x ≤ M) (hy : w y ≤ M) :
    w ((x + y) ^ (q' + 1) - x ^ (q' + 1) - y ^ (q' + 1)) ≤ κ * M ^ (q' + 1) := by
  have : (x + y) ^ (q' + 1) - x ^ (q' + 1) - y ^ (q' + 1) =
      ∑ i ∈ Finset.range q', x ^ (i + 1) * y ^ (q' + 1 - (i + 1)) * ((q' + 1).choose (i + 1) : ℕ) := by
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp
  rw [this]
  refine w.map_sum_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [map_mul, map_mul, map_pow, map_pow]
  calc w x ^ (i + 1) * w y ^ (q' + 1 - (i + 1)) * w (((q' + 1).choose (i + 1) : ℕ) : Ω)
      ≤ M ^ (i + 1) * M ^ (q' + 1 - (i + 1)) * κ := by
        gcongr
        exact hch i hi
    _ = κ * M ^ (q' + 1) := by
        rw [← pow_add, mul_comm]; congr 2; omega

theorem valuation_add_pow_le {p : ℕ} (hp : p.Prime) (j : ℕ) (x y : Ω) (M : ℝ≥0) (hx : w x ≤ M) (hy : w y ≤ M) :
    w ((x + y) ^ p ^ j - x ^ p ^ j - y ^ p ^ j) ≤ w (p : Ω) * M ^ p ^ j := by
  obtain ⟨q', hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hp.pos j).ne'
  have hch : ∀ i < q', w (((q' + 1).choose (i + 1) : ℕ) : Ω) ≤ w (p : Ω) := fun i hi => by
    have := valuation_choose_le w hp j (i + 1) (by omega) (by omega)
    rwa [hq] at this
  rw [hq]
  exact valuation_add_pow_le_of_forall_le w q' x y M _ hch hx hy

theorem root_close_bound_at_zero {p : ℕ} (hp : p.Prime) : IsRamifiedReducible Ω w p := by
  intro U c c' a j
  have h1 : w (c - c') ≤ max (w (U - c)) (w (U - c')) := by
    have : c - c' = (U - c') - (U - c) := by ring
    rw [this]
    exact w.map_sub_le (le_max_right _ _) (le_max_left _ _)
  have h2 := valuation_add_pow_le w hp j (U - c) (c - c') _ (le_max_left _ (w (U - c'))) h1
  have h3 : (U - c') ^ p ^ j - (a + (c - c') ^ p ^ j) = ((U - c) ^ p ^ j - a) +
      (((U - c) + (c - c')) ^ p ^ j - (U - c) ^ p ^ j - (c - c') ^ p ^ j) := by
    have : U - c + (c - c') = U - c' := by ring
    rw [this]; ring
  rw [h3]
  exact w.map_add_le (le_max_left _ _) (h2.trans (le_max_right _ _))

theorem root_close_bound_forall : AllRamifiedReducible.{u} := fun _ hp _ _ _ _ _ _ _ w _ _ _ => root_close_bound_at_zero w hp.out

theorem valuation_neg_pow_le {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0 < j) {a b : Ω} (hb : b ^ p ^ j = a) :
    w (a + (-b) ^ p ^ j) ≤ w (p : Ω) * w a := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have : Even (2 ^ j) := (Nat.even_pow.2 ⟨even_two, hj.ne'⟩)
    rw [this.neg_pow, hb, ← two_mul, map_mul]
    simp
  · rw [(hodd.pow).neg_pow, hb, add_neg_cancel, map_zero]
    exact zero_le

variable {k : Type u} [Field k] [Algebra k Ω]

theorem root_bound_at_zero {p : ℕ} (hp : p.Prime) {ϑ : ℝ≥0} (hϑ : ϑ < 1) : IsRootReducible k Ω w p ϑ := by
  intro E U c a j ⟨_, hc, hadm, hlt, _⟩ β hβ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero, pow_one] at hβ hlt
    rw [pow_one] at hlt
    have : U - β = U - c - a := by rw [← hβ]; ring
    rwa [this]
  have hq : p ^ j ≠ 0 := (pow_pos hp.pos j).ne'
  have hρR : LocalUniformization.dist w U E ≤ w (U - c) := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.dist_le w U E hc
  have ha : w a ≤ w (U - c) ^ p ^ j := by
    have : a = (U - c) ^ p ^ j - ((U - c) ^ p ^ j - a) := by ring
    rw [this]
    exact w.map_sub_le (by rw [map_pow]) (hlt.le.trans (pow_le_pow_left₀ zero_le hρR _))
  have hb : w (β - c) ≤ w (U - c) := by
    refine le_of_pow_le_pow_left₀ hq zero_le ?_
    rw [← map_pow, hβ]; exact ha
  have hsmall : w (p : Ω) * w (U - c) ^ p ^ j < LocalUniformization.dist w U E ^ p ^ j :=
    (hadm hj).2.trans_le (mul_le_of_le_one_left' hϑ.le)
  have h1 := valuation_add_pow_le w hp j (U - c) (-(β - c)) (w (U - c)) le_rfl (by rw [Valuation.map_neg]; exact hb)
  have h2 := valuation_neg_pow_le w hp hj hβ
  have h3 : (U - β) ^ p ^ j = (((U - c) + -(β - c)) ^ p ^ j - (U - c) ^ p ^ j - (-(β - c)) ^ p ^ j) +
      ((U - c) ^ p ^ j - a) + (a + (-(β - c)) ^ p ^ j) := by
    have : U - c + -(β - c) = U - β := by ring
    rw [this]; ring
  refine lt_of_pow_lt_pow_left₀ (p ^ j) zero_le ?_
  rw [← map_pow, h3]
  refine w.map_add_lt (w.map_add_lt (h1.trans_lt hsmall) hlt) (lt_of_le_of_lt (h2.trans ?_) hsmall)
  gcongr

theorem root_bound_forall : AllRootReducible.{u} := fun _ hp _ _ _ _ _ _ _ w _ _ _ _ _ hϑ => root_bound_at_zero w hp.out hϑ

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
