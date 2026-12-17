import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.TiltSurjectivity
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting

def IsCompleteRing {R : Type u} [Ring R] (v : Valuation R ℝ≥0) : Prop :=
  ∀ a : ℕ → R, (∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, v (a m - a n) < ε) →
    ∃ b : R, ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n ≥ N, v (a n - b) < ε

variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} [Fact p.Prime] [MixedCharValuedField p w]

theorem exists_norm_p_pow_lt {ε : ℝ≥0} (hε : 0 < ε) : ∃ n : ℕ, w (p : Ω) ^ p ^ n < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (MixedCharValuedField.wp_lt (p := p) (w := w))
  refine ⟨n, lt_of_le_of_lt ?_ hn⟩
  exact pow_le_pow_of_le_one zero_le (le_of_lt MixedCharValuedField.wp_lt)
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

theorem isComplete_valuation : IsCompleteRing (tiltValuation p w) := by
  intro a ha
  have hN : ∀ n : ℕ, ∃ N, ∀ k ≥ N, ∀ l ≥ N, PreTilt.coeff n (a k) = PreTilt.coeff n (a l) := by
    intro n
    obtain ⟨N, hN⟩ := ha (w (p : Ω) ^ p ^ n) (pow_pos (norm_p_pos p) _)
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [← sub_eq_zero, ← map_sub, coeff_eq_zero_iff]
    exact (hN k hk l hl).le
  choose N hN using hN
  have hc : ∀ n, PreTilt.coeff (n + 1) (a (N (n + 1))) ^ p = PreTilt.coeff n (a (N n)) := by
    intro n
    rw [hN (n + 1) (N (n + 1)) le_rfl (max (N n) (N (n + 1))) (le_max_right _ _),
      PreTilt.coeff_pow_p]
    exact hN n _ (le_max_left _ _) _ le_rfl
  let b : tiltIntegers p w := ⟨fun n => PreTilt.coeff n (a (N n)), hc⟩
  have hb : ∀ n, PreTilt.coeff n b = PreTilt.coeff n (a (N n)) := fun n => rfl
  refine ⟨b, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_norm_p_pow_lt (p := p) (w := w) hε
  refine ⟨N n, fun k hk => lt_of_le_of_lt ?_ hn⟩
  rw [← coeff_eq_zero_iff, map_sub, hb, sub_eq_zero]
  exact hN n k hk _ le_rfl

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting
