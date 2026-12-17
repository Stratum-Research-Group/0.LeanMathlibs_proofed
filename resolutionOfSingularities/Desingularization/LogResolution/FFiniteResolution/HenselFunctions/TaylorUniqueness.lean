import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorUniqueness

open Filter Topology

theorem eq_of_eq_on_pBasis_of_norm_sub_le_decidableEq {R F : Type*} [CommRing R] [NormedField F] [IsUltrametricDist F] (p : ℕ)
    [Fact p.Prime] [CharP R p] [CharP F p] {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (ht : ∀ a : R, ∃ c : (ι → Fin p) → R, a = ∑ I, (∏ i, t i ^ (I i : ℕ)) * c I ^ p)
    (P Q : R →+* F) (hP : ∀ r, ‖P r‖ ≤ 1) (hQ : ∀ r, ‖Q r‖ ≤ 1) (hPQ : ∀ i, Q (t i) = P (t i))
    (c : ℝ) (hc : c < 1) (hcl : ∀ r, ‖Q r - P r‖ ≤ c) : Q = P := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  have hc'1 : c' < 1 := max_lt hc (by norm_num)
  have step : ∀ d : ℝ, 0 ≤ d → d ≤ c' → (∀ r, ‖Q r - P r‖ ≤ d) → ∀ r, ‖Q r - P r‖ ≤ d * c' := by
    intro d hd0 hdc hd r
    obtain ⟨e, he⟩ := ht r
    have hexp : Q r - P r = ∑ I, P (∏ i, t i ^ (I i : ℕ)) * (Q (e I) - P (e I)) ^ p := by
      rw [he]
      simp only [map_sum, map_mul, map_prod, map_pow, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [sub_pow_char, mul_sub]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hPQ]
    rw [hexp]
    have hdp : d ^ p ≤ d * c' := by
      calc d ^ p = d * d ^ (p - 1) := by
              rw [← pow_succ']; congr 1; omega
        _ ≤ d * d := by
              apply mul_le_mul_of_nonneg_left _ hd0
              calc d ^ (p - 1) ≤ d ^ 1 :=
                    pow_le_pow_of_le_one hd0 (le_trans hdc hc'1.le) (by omega)
                _ = d := pow_one d
        _ ≤ d * c' := mul_le_mul_of_nonneg_left hdc hd0
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hd0 hc'0) ?_
    intro I _
    rw [norm_mul, norm_pow]
    calc ‖P (∏ i, t i ^ (I i : ℕ))‖ * ‖Q (e I) - P (e I)‖ ^ p
        ≤ 1 * d ^ p := by
          apply mul_le_mul (hP _) (pow_le_pow_left₀ (norm_nonneg _) (hd _) p)
            (by positivity) zero_le_one
      _ = d ^ p := one_mul _
      _ ≤ d * c' := hdp
  have bound : ∀ n : ℕ, ∀ r, ‖Q r - P r‖ ≤ c' ^ (n + 1) := by
    intro n
    induction n with
    | zero => intro r; rw [zero_add, pow_one]; exact (hcl r).trans (le_max_left _ _)
    | succ n ih =>
      intro r
      rw [pow_succ]
      exact step _ (pow_nonneg hc'0 _)
        (by calc c' ^ (n + 1) ≤ c' ^ 1 := pow_le_pow_of_le_one hc'0 hc'1.le (by omega)
              _ = c' := pow_one _) ih r
  ext r
  have h0 : ‖Q r - P r‖ ≤ 0 := by
    have ht' : Tendsto (fun n : ℕ => c' ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc'0 hc'1).comp (tendsto_add_atTop_nat 1)
    exact ge_of_tendsto' ht' (fun n => bound n r)
  have : Q r - P r = 0 := norm_le_zero_iff.mp h0
  exact sub_eq_zero.mp this

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorUniqueness
