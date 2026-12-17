import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.MonicRootLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Polynomial NNReal Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.sum_mul_pow_eq_pow_mul_sum_reverse {R : Type*} [CommRing R] (d : ℕ) (u : ℕ → R) (x β : R) (hx : β * x = 1) :
    ∑ k ∈ range (d + 1), u k * x ^ k = x ^ d * ∑ i ∈ range (d + 1), u (d - i) * β ^ i := by
  rw [← sum_range_reflect, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
  have e : d + 1 - 1 - i = d - i := by omega
  rw [e]
  have : x ^ d = x ^ (d - i) * x ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [this]
  have h1 : x ^ i * β ^ i = 1 := by rw [← mul_pow, mul_comm, hx, one_pow]
  calc u (d - i) * x ^ (d - i) = u (d - i) * x ^ (d - i) * (x ^ i * β ^ i) := by rw [h1, mul_one]
    _ = x ^ (d - i) * x ^ i * (u (d - i) * β ^ i) := by ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_root_radius (d : ℕ) (hd : 0 < d) (n : ℕ → ℝ≥0) (n0 : ℝ≥0) (h0 : n 0 = n0) (hn0 : 0 < n0)
    (hnd : n d = 1) (hle1 : n0 ≤ 1) :
    ∃ m : ℝ≥0, 0 < m ∧ m ≤ 1 ∧ (∀ k ≤ d, m ^ k * n k ≤ n0) ∧
      ∃ k0, 1 ≤ k0 ∧ k0 ≤ d ∧ m ^ k0 * n k0 = n0 := by
  set K := (range (d + 1)).filter (fun k => 1 ≤ k ∧ n k ≠ 0) with hK
  have hdK : d ∈ K := by
    rw [hK, mem_filter, mem_range]; exact ⟨by omega, by omega, by rw [hnd]; exact one_ne_zero⟩
  set g : ℕ → ℝ≥0 := fun k => (n0 / n k) ^ ((k : ℝ)⁻¹) with hg
  set m := K.inf' ⟨d, hdK⟩ g with hm
  have hgk : ∀ k ∈ K, g k ^ k * n k = n0 := by
    intro k hk
    rw [hK, mem_filter] at hk
    rw [hg]
    simp only
    rw [NNReal.rpow_inv_natCast_pow _ (by omega), div_mul_cancel₀ _ hk.2.2]
  have hmK : ∀ k ∈ K, m ^ k * n k ≤ n0 := by
    intro k hk
    rw [← hgk k hk]
    gcongr
    exact inf'_le _ hk
  have hall : ∀ k ≤ d, m ^ k * n k ≤ n0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, one_mul, h0]
    by_cases hnk : n k = 0
    · rw [hnk, mul_zero]; exact zero_le
    exact hmK k (by rw [hK, mem_filter, mem_range]; exact ⟨by omega, hk0, hnk⟩)
  obtain ⟨k0, hk0K, hk0⟩ := exists_mem_eq_inf' ⟨d, hdK⟩ g
  have hk0' := hk0K
  rw [hK, mem_filter, mem_range] at hk0'
  have heq : m ^ k0 * n k0 = n0 := by rw [hm, hk0, hgk k0 hk0K]
  have hm0 : 0 < m := by
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ m) with h | h
    · exfalso
      rw [← h, zero_pow (by omega), zero_mul] at heq
      exact hn0.ne heq
    · exact h
  have hm1 : m ≤ 1 := by
    have := hall d le_rfl
    rw [hnd, mul_one] at this
    exact (pow_le_one_iff_of_nonneg (zero_le : (0:ℝ≥0) ≤ m) (by omega)).1 (this.trans hle1)
  exact ⟨m, hm0, hm1, hall, k0, hk0'.2.1, by omega, heq⟩

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_norm_eval_le_mul_norm_eval (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hQ : QuotSpanEquivUntiltQuot V) (hAC : MonicPolynomialsHaveRoots V)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (ϖ : O)
    (hϖ : untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ) (hϖ1 : V.v ϖ < 1)
    (f : (UntiltRing V ξ)[X]) (hf : f.Monic) (d : ℕ) (hd : f.natDegree = d) (hd0 : 0 < d)
    (a : UntiltRing V ξ) (ha : f.eval a ≠ 0) :
    ∃ a', untiltRingNorm V ξ (f.eval a') ≤ V.v ϖ * untiltRingNorm V ξ (f.eval a) ∧
      untiltRingNorm V ξ (a' - a) ^ d ≤ untiltRingNorm V ξ (f.eval a) := by
  have hnt := nontrivial_untiltRing V hN hξ
  set F := taylor a f with hF
  have hFd : F.natDegree = d := by rw [hF, natDegree_taylor, hd]
  have hF1 : F.coeff d = 1 := by
    have h := leadingCoeff_taylor (r := a) (f := f)
    rw [hf.leadingCoeff, ← hF] at h
    rw [← hFd]; exact h
  have hF0 : F.coeff 0 = f.eval a := taylor_coeff_zero a f
  have hev : ∀ s, f.eval (s + a) = ∑ k ∈ range (d + 1), F.coeff k * s ^ k := by
    intro s; rw [← taylor_eval, ← hF, eval_eq_sum_range, hFd]
  have hn0 : 0 < untiltRingNorm V ξ (f.eval a) :=
    pos_iff_ne_zero.2 (fun h => ha ((untiltRingNorm_eq_zero_iff V hN hξ _).1 h))
  obtain ⟨m, hm0, hm1, hall, k0, hk01, hk0d, hk0⟩ :=
    exists_root_radius d hd0 (fun k => untiltRingNorm V ξ (F.coeff k)) (untiltRingNorm V ξ (f.eval a)) (by simp only [hF0])
      hn0 (by simp only [hF1, untiltRingNorm_one V hN hξ]) (untiltRingNorm_le_one V hN hξ _)
  obtain ⟨c, hc⟩ := V.exists_val m hm0 hm1
  set γ : UntiltRing V ξ := Ideal.Quotient.mk _ (WittVector.teichmuller p c) with hγdef
  have hγ : untiltRingNorm V ξ γ = m := by rw [hγdef, untiltRingNorm_mk_teichmuller V hN hξ, hc]
  have hu : ∀ k, ∃ u, F.coeff k * γ ^ k = f.eval a * u := by
    intro k
    apply exists_eq_mul_of_untiltRingNorm_le V hN hξ
    rw [untiltRingNorm_mul V hN hξ, untiltRingNorm_pow V hN hξ, hγ, mul_comm]
    by_cases hk : k ≤ d
    · exact hall k hk
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), (untiltRingNorm_eq_zero_iff V hN hξ 0).2 rfl, mul_zero]
      exact zero_le
  choose u hu using hu
  set u' : ℕ → UntiltRing V ξ := fun k => if k = 0 then 1 else u k with hu'def
  have hu' : ∀ k, F.coeff k * γ ^ k = f.eval a * u' k := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hu'def, hF0]
    · simp only [hu'def, if_neg hk]; exact hu k
  have huk0 : untiltRingNorm V ξ (u' k0) = 1 := by
    have h := congrArg (untiltRingNorm V ξ) (hu' k0)
    rw [untiltRingNorm_mul V hN hξ, untiltRingNorm_pow V hN hξ, hγ, untiltRingNorm_mul V hN hξ, mul_comm, hk0] at h
    have h2 : untiltRingNorm V ξ (f.eval a) * untiltRingNorm V ξ (u' k0) = untiltRingNorm V ξ (f.eval a) * 1 := by
      rw [mul_one]; exact h.symm
    exact mul_left_cancel₀ hn0.ne' h2
  set w : ℕ → UntiltRing V ξ := fun i => u' (d - i) with hw
  obtain ⟨β, hβ, z, hz⟩ := exists_isUnit_root_mod_of_coeff_norm_eq_one V hN hQ hAC hξ ϖ hϖ hϖ1 d w
    (by simp [hw, hu'def]) (d - k0) (by omega)
    (by simp only [hw]; rw [show d - (d - k0) = k0 by omega]; exact huk0)
  obtain ⟨x, hx⟩ := hβ.exists_right_inv
  refine ⟨γ * x + a, ?_, ?_⟩
  · have e1 : ∑ k ∈ range (d + 1), F.coeff k * (γ * x) ^ k =
        f.eval a * ∑ k ∈ range (d + 1), u' k * x ^ k := by
      rw [mul_sum]
      refine sum_congr rfl (fun k _ => ?_)
      rw [mul_pow, ← mul_assoc, hu', mul_assoc]
    rw [hev, e1, sum_mul_pow_eq_pow_mul_sum_reverse d u' x β hx]
    have e2 : ∑ i ∈ range (d + 1), u' (d - i) * β ^ i = ∑ i ∈ range (d + 1), w i * β ^ i := rfl
    rw [e2, hz, untiltRingNorm_mul V hN hξ, untiltRingNorm_mul V hN hξ, untiltRingNorm_mul V hN hξ, untiltRingNorm_pow V hN hξ, untiltRingNorm_mk_teichmuller V hN hξ,
      mul_comm (V.v ϖ) (untiltRingNorm V ξ (eval a f))]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0:ℝ≥0) ≤ _)
    calc untiltRingNorm V ξ x ^ d * (V.v ϖ * untiltRingNorm V ξ z) ≤ 1 * (V.v ϖ * 1) := by
          gcongr
          · exact pow_le_one₀ zero_le (untiltRingNorm_le_one V hN hξ x)
          · exact untiltRingNorm_le_one V hN hξ z
      _ = V.v ϖ := by rw [one_mul, mul_one]
  · rw [add_sub_cancel_right, untiltRingNorm_mul V hN hξ, hγ]
    have h1 := hall d le_rfl
    rw [hF1, untiltRingNorm_one V hN hξ, mul_one] at h1
    refine le_trans ?_ h1
    gcongr
    calc m * untiltRingNorm V ξ x ≤ m * 1 := by gcongr; exact untiltRingNorm_le_one V hN hξ x
      _ = m := mul_one m

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed
