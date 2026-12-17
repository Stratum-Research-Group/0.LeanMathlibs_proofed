import Desingularization.FunctorialResolution.BlowupChartFiniteness.IntegrallyClosedSubalgebras
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartFiniteness

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds Desingularization.FunctorialResolution.ValuativeIdealOverlaps

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def denominatorIdeal {Y : Subalgebra A K} {t : K} (ht : t ∈ Y) (htu : IsUnit t) (J : Ideal Y) : Ideal (adjoinInverse Y t) where
  carrier := {z | ∃ N : ℕ, ∃ j ∈ J, t ^ N * (z : K) = (j : K)}
  add_mem' {a b} ha hb := by
    obtain ⟨N₁, j₁, hj₁, e₁⟩ := ha
    obtain ⟨N₂, j₂, hj₂, e₂⟩ := hb
    refine ⟨N₁ + N₂, (⟨t, ht⟩ : Y) ^ N₂ * j₁ + (⟨t, ht⟩ : Y) ^ N₁ * j₂,
      J.add_mem (J.mul_mem_left _ hj₁) (J.mul_mem_left _ hj₂), ?_⟩
    push_cast [← e₁, ← e₂]; ring
  zero_mem' := ⟨0, 0, J.zero_mem, by simp⟩
  smul_mem' c z hz := by
    obtain ⟨N, j, hj, e⟩ := hz
    obtain ⟨M, hM⟩ := exists_pow_mul_mem_of_mem_localization ht htu c.2
    refine ⟨M + N, ⟨_, hM⟩ * j, J.mul_mem_left _ hj, ?_⟩
    push_cast [← e, smul_eq_mul]; ring

lemma map_le_denominatorIdeal {Y : Subalgebra A K} {t : K} (ht : t ∈ Y) (htu : IsUnit t) (J : Ideal Y) :
    Ideal.map (Subalgebra.inclusion (le_localization Y t)) J ≤ denominatorIdeal ht htu J := by
  rw [Ideal.map_le_iff_le_comap]
  intro j hj
  rw [Ideal.mem_comap]
  show ∃ N : ℕ, ∃ j' ∈ J, t ^ N * ((Subalgebra.inclusion (le_localization Y t) j : adjoinInverse Y t) : K) = (j' : K)
  exact ⟨0, j, hj, by simp⟩

lemma denominatorIdeal_exponent_mono {Y : Subalgebra A K} {t : K} (ht : t ∈ Y) {J : Ideal Y} {z : K} {N : ℕ} {j : Y} (hj : j ∈ J)
    (e : t ^ N * z = j) {N' : ℕ} (hN : N ≤ N') : ∃ j' ∈ J, t ^ N' * z = (j' : K) := by
  refine ⟨(⟨t, ht⟩ : Y) ^ (N' - N) * j, J.mul_mem_left _ hj, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  simp only [Nat.add_sub_cancel_left, Subalgebra.coe_mul, Subalgebra.coe_pow, ← e]
  ring

lemma exists_pow_mul_mem_integralClosureIdeal {Y : Subalgebra A K} {t : K} (ht : t ∈ Y) (htu : IsUnit t) (I : Ideal Y) (f : adjoinInverse Y t)
    (hf : f ∈ integralClosureOfIdeal (Ideal.map (Subalgebra.inclusion (le_localization Y t)) I)) :
    ∃ N : ℕ, ∃ hN : t ^ N * (f : K) ∈ Y, (⟨_, hN⟩ : Y) ∈ integralClosureOfIdeal I := by
  obtain ⟨n, c, hn, hc, hsum⟩ := hf
  obtain ⟨N₀, hN₀⟩ := exists_pow_mul_mem_of_mem_localization ht htu f.2
  
  have hden : ∀ k, ∃ M : ℕ, ∃ j ∈ I ^ k, t ^ M * (c k : K) = (j : K) := by
    intro k
    have hk : c k ∈ Ideal.map (Subalgebra.inclusion (le_localization Y t)) (I ^ k) := by
      rw [Ideal.map_pow]; exact hc k
    exact map_le_denominatorIdeal ht htu (I ^ k) hk
  choose M hM using hden
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = N₀ + ∑ k ∈ Finset.range (n + 1), M k := ⟨_, rfl⟩
  have hML : ∀ k, k ≤ n → M k ≤ L := by
    intro k hk
    have : M k ≤ ∑ k ∈ Finset.range (n + 1), M k :=
      Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    omega
  have hL : t ^ L * (f : K) ∈ Y := by
    have : t ^ L * (f : K) = t ^ (L - N₀) * (t ^ N₀ * (f : K)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    exact Y.mul_mem (Y.pow_mem ht _) hN₀
  
  have hnew : ∀ k, ∃ j ∈ I ^ k, (1 ≤ k → k ≤ n → t ^ (L * k) * (c k : K) = (j : K)) := by
    intro k
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · obtain ⟨j, hj, e⟩ := hM k
      have hle : M k ≤ L * k := le_trans (hML k hk.2) (Nat.le_mul_of_pos_right L hk.1)
      obtain ⟨j', hj', e'⟩ := denominatorIdeal_exponent_mono ht hj e hle
      exact ⟨j', hj', fun _ _ => e'⟩
    · exact ⟨0, Ideal.zero_mem _, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose c' hc'I hc'e using hnew
  refine ⟨L, hL, n, c', hn, hc'I, ?_⟩
  apply Subtype.ext
  have hK := congrArg (fun x : adjoinInverse Y t => (x : K)) hsum
  simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_zero, Subalgebra.coe_mul,
    AddSubmonoidClass.coe_finsetSum] at hK
  simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_zero, Subalgebra.coe_mul,
    AddSubmonoidClass.coe_finsetSum]
  have hterm : ∀ i ∈ Finset.range n,
      (c' (n - i) : K) * (t ^ L * (f : K)) ^ i = t ^ (L * n) * ((c (n - i) : K) * (f : K) ^ i) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [← hc'e (n - i) (by omega) (by omega)]
    have hsplit : L * n = L * (n - i) + L * i := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hi'.le]
    rw [mul_pow, ← pow_mul, hsplit, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_pow, ← pow_mul]
  rw [← mul_add, hK, mul_zero]

end

end Desingularization.FunctorialResolution.BlowupChartFiniteness
