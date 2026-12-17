import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

theorem ringHomEqOfValuationCloseConductor : RingHomEqOfValuationCloseConductor.{u} p := by
  intro A Ω _ _ _ _ _ ι _ _ τ j hj w φ ψ δ hφ hψ hτ hδ hW
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : ∀ B : NNReal, (∀ a, w (φ a - ψ a) ≤ B) → ∀ a, w (φ j) ^ p * w (φ a - ψ a) ≤ B ^ p := by
    intro B hB a
    obtain ⟨b, hb⟩ := hj a
    have e2 : φ (j ^ p * a) - ψ (j ^ p * a) = ∑ I, φ (pMonomial p τ I) * (φ (b I) - ψ (b I)) ^ p := by
      rw [hb, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      have : ψ (pMonomial p τ I) = φ (pMonomial p τ I) := by simp [pMonomial, map_prod, map_pow, hτ]
      rw [sub_pow_char, map_mul, map_mul, map_pow, map_pow, this]; ring
    have e1 : φ j ^ p * (φ a - ψ a) = (φ (j ^ p * a) - ψ (j ^ p * a)) - (φ j - ψ j) ^ p * ψ a := by
      rw [sub_pow_char, map_mul, map_mul, map_pow, map_pow]; ring
    rw [← map_pow, ← map_mul, e1, e2]
    apply Valuation.map_sub_le
    · apply Valuation.map_sum_le
      intro I _
      rw [map_mul, map_pow]
      calc w (φ (pMonomial p τ I)) * w (φ (b I) - ψ (b I)) ^ p ≤ 1 * B ^ p :=
            mul_le_mul' (hφ _) (pow_le_pow_left₀ zero_le (hB _) _)
        _ = B ^ p := one_mul _
    · rw [map_mul, map_pow]
      calc w (φ j - ψ j) ^ p * w (ψ a) ≤ B ^ p * 1 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le (hB _) _) (hψ _)
        _ = B ^ p := mul_one _
  set W := w (φ j) ^ p with hWdef
  have hW0 : 0 < W := lt_of_le_of_lt zero_le hW
  set r := δ ^ (p - 1) / W with hr
  have hr1 : r < 1 := by rw [hr, div_lt_one hW0]; exact hW
  have bound : ∀ n : ℕ, ∀ a, w (φ a - ψ a) ≤ δ * r ^ n := by
    intro n
    induction n with
    | zero => simpa using hδ
    | succ n ih =>
      intro a
      have hBd : δ * r ^ n ≤ δ :=
        mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hr1.le)
      have h1 := key _ ih a
      have h2 : (δ * r ^ n) ^ p ≤ (δ * r ^ n) * δ ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        exact mul_le_mul_right (pow_le_pow_left₀ zero_le hBd _) _
      have h3 : w (φ a - ψ a) * W ≤ (δ * r ^ n) * δ ^ (p - 1) := by
        rw [mul_comm]; exact h1.trans h2
      have h4 : w (φ a - ψ a) ≤ (δ * r ^ n) * δ ^ (p - 1) / W := (le_div_iff₀ hW0).2 h3
      calc w (φ a - ψ a) ≤ (δ * r ^ n) * δ ^ (p - 1) / W := h4
        _ = δ * r ^ (n + 1) := by rw [hr, pow_succ, mul_div_assoc, mul_assoc]
  ext a
  by_contra hne
  have hx : 0 < w (φ a - ψ a) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact sub_ne_zero.2 hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx (add_pos_of_nonneg_of_pos (zero_le (a := δ)) one_pos)) hr1
  have h5 : (δ + 1) * r ^ n < w (φ a - ψ a) := by
    rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos (zero_le (a := δ)) one_pos)] at hn
    rw [mul_comm]; exact hn
  have h6 : δ * r ^ n ≤ (δ + 1) * r ^ n := mul_le_mul_left (le_add_of_nonneg_right zero_le) _
  exact absurd (bound n a) (not_le.2 (lt_of_le_of_lt h6 h5))

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor
