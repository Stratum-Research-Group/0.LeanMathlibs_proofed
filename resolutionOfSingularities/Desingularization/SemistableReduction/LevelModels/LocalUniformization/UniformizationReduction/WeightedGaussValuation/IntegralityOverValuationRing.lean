import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Mathlib
open scoped NNReal
open Polynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation

theorem exists_monic_relation_of_isIntegral_map {O F L : Type*} [CommRing O] [Field F] [Field L] [Algebra O L] (ψ : F →+* L)
    (B : Subalgebra O L) (P : F → Prop) (hB : ∀ b ∈ B, ∃ β, ψ β = b ∧ P β) (ζ : F)
    (hz : IsIntegral B (ψ ζ)) :
    ∃ (n : ℕ) (β : ℕ → F), (∀ i, P (β i)) ∧ ζ ^ n + ∑ i ∈ Finset.range n, β i * ζ ^ i = 0 := by
  obtain ⟨p, hmon, hev⟩ := hz
  choose! γ hγ hγP using hB
  refine ⟨p.natDegree, fun i => γ (p.coeff i), fun i => hγP _ (p.coeff i).2, ?_⟩
  apply ψ.injective
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, map_one, one_mul] at hev
  rw [map_zero, ← hev, map_add, map_sum, map_pow, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hγ _ (p.coeff i).2]
  rfl

theorem valuation_le_one_of_isIntegral_map {O F L : Type*} [CommRing O] [Field F] [Field L] [Algebra O L] (ψ : F →+* L)
    (v : Valuation F ℝ≥0) (B : Subalgebra O L) (hB : ∀ b ∈ B, ∃ β, ψ β = b ∧ v β ≤ 1) (ζ : F)
    (hz : IsIntegral B (ψ ζ)) : v ζ ≤ 1 := by
  obtain ⟨n, β, hβ, hsum⟩ := exists_monic_relation_of_isIntegral_map ψ B (fun β => v β ≤ 1) hB ζ hz
  by_contra hlt
  rw [not_le] at hlt
  have hz : ζ ^ n = -∑ i ∈ Finset.range n, β i * ζ ^ i := eq_neg_iff_add_eq_zero.mpr hsum
  have h1 : v (ζ ^ n) < v (ζ ^ n) := by
    conv_lhs => rw [hz]
    rw [Valuation.map_neg]
    refine v.map_sum_lt (by rw [map_pow]; exact pow_ne_zero _ (lt_trans zero_lt_one hlt).ne') fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc v (β i) * v ζ ^ i ≤ 1 * v ζ ^ i := mul_le_mul_of_nonneg_right (hβ i) (by positivity)
      _ = v ζ ^ i := one_mul _
      _ < v ζ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  exact lt_irrefl _ h1

theorem exists_isIntegral_pow_mul_of_monic_relation {R K : Type*} [CommRing R] [Field K] [Algebra R K] (s : R) (ζ : K) (n : ℕ) (β : ℕ → K)
    (hc : ∀ i, ∃ N : ℕ, ∃ d : R, algebraMap R K d = algebraMap R K s ^ N * β i)
    (he : ζ ^ n + ∑ i ∈ Finset.range n, β i * ζ ^ i = 0) :
    ∃ M : ℕ, IsIntegral R (algebraMap R K s ^ M * ζ) := by
  choose N d hd using hc
  let M := ∑ i ∈ Finset.range n, N i
  have hN : ∀ i ∈ Finset.range n, N i ≤ M := fun i hi => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  refine ⟨M, X ^ n + ∑ i ∈ Finset.range n, C (d i * s ^ (M * (n - i) - N i)) * X ^ i, ?_, ?_⟩
  · apply monic_X_pow_add
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i hi => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
  · simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_mul, map_pow]
    have key : ∀ i ∈ Finset.range n, algebraMap R K (d i) * algebraMap R K s ^ (M * (n - i) - N i) *
        (algebraMap R K s ^ M * ζ) ^ i = algebraMap R K s ^ (M * n) * (β i * ζ ^ i) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e1 : N i ≤ M * (n - i) := (hN i hi).trans (Nat.le_mul_of_pos_right _ (by omega))
      rw [hd, mul_pow, ← pow_mul]
      calc _ = algebraMap R K s ^ (N i + (M * (n - i) - N i) + M * i) * (β i * ζ ^ i) := by ring
        _ = _ := by rw [Nat.add_sub_cancel' e1, ← mul_add, Nat.sub_add_cancel hi'.le]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← pow_mul, ← mul_add, he, mul_zero]

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.WeightedGaussValuation
