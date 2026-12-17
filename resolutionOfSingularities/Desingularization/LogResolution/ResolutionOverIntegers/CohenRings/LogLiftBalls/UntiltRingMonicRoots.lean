import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.RootRadius
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingRootExistence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Polynomial NNReal Finset

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.sub_mem_pow_of_succ_sub_mem_pow {R : Type*} [CommRing R] (I : Ideal R) (f : ℕ → R)
    (h : ∀ k, f (k + 1) - f k ∈ I ^ k) : ∀ m n, m ≤ n → f n - f m ∈ I ^ m := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have e : f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right hmn (h n)) ih

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_limit_of_isPrecomplete {R : Type*} [CommRing R] (I : Ideal R) (hI : IsPrecomplete I R) (f : ℕ → R)
    (h : ∀ m n, m ≤ n → f n - f m ∈ I ^ m) : ∃ L, ∀ n, f n - L ∈ I ^ n := by
  obtain ⟨L, hL⟩ := hI.prec (f := f) (fun {m n} hmn => by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact neg_mem (h m n hmn))
  refine ⟨L, fun n => ?_⟩
  have key := hL n
  rwa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at key

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_limit_of_untiltRingNorm_sub_le (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hA : WittIsAdicComplete V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (ϖ1 : O) (h0 : ϖ1 ≠ 0) (h1 : V.v ϖ1 < 1) (s : ℕ → UntiltRing V ξ)
    (hs : ∀ n, untiltRingNorm V ξ (s (n + 1) - s n) ≤ V.v ϖ1 ^ n) :
    ∃ a, ∀ n, untiltRingNorm V ξ (s n - a) ≤ V.v ϖ1 ^ n := by
  have hπ : ∀ n, untiltRingNorm V ξ ((Ideal.Quotient.mk (Ideal.span {ξ})
      (WittVector.teichmuller p ϖ1)) ^ n) = V.v ϖ1 ^ n :=
    fun n => by rw [untiltRingNorm_pow V hN hξ, untiltRingNorm_mk_teichmuller V hN hξ]
  have hz : ∀ n, ∃ z : WittVector p O,
      Ideal.Quotient.mk (Ideal.span {ξ}) (WittVector.teichmuller p ϖ1 ^ n * z)
        = s (n + 1) - s n := by
    intro n
    obtain ⟨z', hz'⟩ := exists_eq_mul_of_untiltRingNorm_le V hN hξ (s (n + 1) - s n) _ (by rw [hπ n]; exact hs n)
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
    exact ⟨z, by rw [map_mul, map_pow, hz']⟩
  choose zA hzA using hz
  obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (s 0)
  set S : ℕ → WittVector p O :=
    fun n => a0 + ∑ i ∈ range n, WittVector.teichmuller p ϖ1 ^ i * zA i with hSdef
  have hS : ∀ n, Ideal.Quotient.mk (Ideal.span {ξ}) (S n) = s n := by
    intro n
    induction n with
    | zero => simp [hSdef, ha0]
    | succ n ih =>
      have e : S (n + 1) = S n + WittVector.teichmuller p ϖ1 ^ n * zA n := by
        simp only [hSdef, sum_range_succ]; ring
      rw [e, map_add, ih, hzA n]; ring
  set I := Ideal.span {WittVector.teichmuller p ϖ1} with hI
  have hdiff : ∀ k, S (k + 1) - S k ∈ I ^ k := by
    intro k
    have e : S (k + 1) - S k = WittVector.teichmuller p ϖ1 ^ k * zA k := by
      simp only [hSdef, sum_range_succ]; ring
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k)
  obtain ⟨L, hL⟩ := exists_limit_of_isPrecomplete I (hA ϖ1 h0 h1).toIsPrecomplete S (sub_mem_pow_of_succ_sub_mem_pow I S hdiff)
  refine ⟨Ideal.Quotient.mk _ L, fun n => ?_⟩
  have h := hL n
  rw [hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  obtain ⟨r, hr⟩ := h
  rw [← hS n, ← map_sub, ← hr, map_mul, map_pow, untiltRingNorm_mul V hN hξ, hπ n]
  calc untiltRingNorm V ξ (Ideal.Quotient.mk _ r) * V.v ϖ1 ^ n ≤ 1 * V.v ϖ1 ^ n := by
        gcongr; exact untiltRingNorm_le_one V hN hξ _
    _ = V.v ϖ1 ^ n := one_mul _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open Polynomial NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed

universe u'

variable {p : ℕ} [Fact p.Prime] {O : Type u'} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.untiltRingMonicHasRoot_of_quotSpanEquivUntiltQuot (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hA : WittIsAdicComplete V)
    (hQ : QuotSpanEquivUntiltQuot V) : UntiltRingMonicHasRoot V := by
  intro hAC ξ hξ f hf hdeg
  set d := f.natDegree with hd
  have hp1 : untiltNorm V ξ (p : WittVector p O) < 1 := (hN ξ hξ).2.2.2.2.2.2.2.2.2.2
  set r0 : ℝ≥0 := max (untiltNorm V ξ (p : WittVector p O)) (1 / 2) with hr0def
  have hr0 : 0 < r0 := lt_max_of_lt_right (by norm_num)
  have hr1 : r0 < 1 := max_lt hp1 (by norm_num)
  obtain ⟨ϖ, hϖv⟩ := V.exists_val r0 hr0 hr1.le
  have hdinv : (0 : ℝ) < (d : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hdeg)
  obtain ⟨ϖ1, hϖ1v⟩ := V.exists_val (r0 ^ ((d : ℝ)⁻¹)) (NNReal.rpow_pos hr0)
    (NNReal.rpow_lt_one hr1 hdinv).le
  have hv1 : V.v ϖ1 < 1 := by rw [hϖ1v]; exact NNReal.rpow_lt_one hr1 hdinv
  have hvd : V.v ϖ1 ^ d = V.v ϖ := by
    rw [hϖ1v, NNReal.rpow_inv_natCast_pow _ hdeg.ne', hϖv]
  have h0 : ϖ1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ1v
    exact (NNReal.rpow_pos hr0).ne' hϖ1v.symm
  have hϖ : untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ := by rw [hϖv]; exact le_max_left _ _
  have hϖ1 : V.v ϖ < 1 := by rw [hϖv]; exact hr1
  have hnext : ∀ a : UntiltRing V ξ, ∃ a', untiltRingNorm V ξ (f.eval a') ≤ V.v ϖ * untiltRingNorm V ξ (f.eval a) ∧
      untiltRingNorm V ξ (a' - a) ^ d ≤ untiltRingNorm V ξ (f.eval a) := by
    intro a
    by_cases ha : f.eval a = 0
    · refine ⟨a, ?_, ?_⟩
      · rw [ha, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_eq_zero_iff V hN hξ 0).2 rfl, mul_zero]
      · rw [sub_self, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_eq_zero_iff V hN hξ 0).2 rfl, zero_pow hdeg.ne']; exact zero_le
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.exists_norm_eval_le_mul_norm_eval V hN hQ hAC hξ ϖ hϖ hϖ1 f hf d rfl hdeg a ha
  choose nx hnx1 hnx2 using hnext
  set s : ℕ → UntiltRing V ξ := fun n => nx^[n] 0 with hsdef
  have hs_succ : ∀ n, s (n + 1) = nx (s n) := fun n => Function.iterate_succ_apply' nx n 0
  have hsf : ∀ n, untiltRingNorm V ξ (f.eval (s n)) ≤ V.v ϖ ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_le_one V hN hξ _
    | succ n ih =>
      rw [hs_succ, pow_succ']
      exact (hnx1 (s n)).trans (by gcongr)
  have hsd : ∀ n, untiltRingNorm V ξ (s (n + 1) - s n) ≤ V.v ϖ1 ^ n := by
    intro n
    have h := (hnx2 (s n)).trans (hsf n)
    rw [← hs_succ, ← hvd, ← pow_mul, mul_comm, pow_mul] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le hdeg.ne').1 h
  obtain ⟨a, ha⟩ := UntiltRingAlgClosed.exists_limit_of_untiltRingNorm_sub_le V hN hA hξ ϖ1 h0 hv1 s hsd
  refine ⟨a, ?_⟩
  rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_eq_zero_iff V hN hξ]
  by_contra hne
  have hpos : 0 < untiltRingNorm V ξ (f.eval a) := pos_iff_ne_zero.2 hne
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos hv1
  have hb : untiltRingNorm V ξ (f.eval a) ≤ V.v ϖ1 ^ n := by
    obtain ⟨q, hq⟩ := sub_dvd_eval_sub (s n) a f
    have e : f.eval a = f.eval (s n) - (s n - a) * q := by rw [← hq]; ring
    rw [e]
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_sub_le V hN hξ _ _).trans (max_le ?_ ?_)
    · refine (hsf n).trans ?_
      have hle : V.v ϖ ≤ V.v ϖ1 := by
        rw [← hvd]; exact pow_le_of_le_one zero_le hv1.le hdeg.ne'
      gcongr
    · rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_mul V hN hξ]
      calc untiltRingNorm V ξ (s n - a) * untiltRingNorm V ξ q ≤ V.v ϖ1 ^ n * 1 := by
            gcongr
            · exact ha n
            · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.untiltRingNorm_le_one V hN hξ q
        _ = V.v ϖ1 ^ n := mul_one _
  exact absurd hb (not_le.2 hn)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
