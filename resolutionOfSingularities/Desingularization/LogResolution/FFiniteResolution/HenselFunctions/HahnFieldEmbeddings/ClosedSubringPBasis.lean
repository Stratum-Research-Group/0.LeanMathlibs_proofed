import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
open Set

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem apply_mem_closedSubring_of_pBasis_mem {g F : Type*} [Field g] [NormedField F] [IsUltrametricDist F] {p e : ℕ} [Fact p.Prime]
    [CharP F p] (t : TaylorDatum g p e) {𝒯 : Subring F} (h𝒯 : IsClosed (𝒯 : Set F)) {π χ : g →+* F}
    (hπ : ∀ c, π c ∈ 𝒯) (hχ1 : ∀ c, ‖χ c‖ ≤ 1) {θ : ℝ} (hθ : θ < 1) (hχπ : ∀ c, ‖χ c - π c‖ ≤ θ)
    (hs : ∀ b, χ (t.s b) ∈ 𝒯) : ∀ c, χ c ∈ 𝒯 := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans (hχπ 0)
  have hs1 : ∀ I : Fin e → Fin p, ‖∏ b, χ (t.s b) ^ (I b : ℕ)‖ ≤ 1 := fun I => by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hχ1 _)
  have key : ∀ m : ℕ, ∀ c : g, ∃ x ∈ 𝒯, ‖χ c - x‖ ≤ θ ^ (p ^ m) := by
    intro m
    induction m with
    | zero => intro c; exact ⟨π c, hπ c, by simpa using hχπ c⟩
    | succ m ih =>
      intro c
      choose x hx hxc using ih
      obtain ⟨a, ha⟩ := t.pb c
      refine ⟨∑ I, (∏ b, χ (t.s b) ^ (I b : ℕ)) * x (a I) ^ p,
        𝒯.sum_mem fun I _ => 𝒯.mul_mem (𝒯.prod_mem fun b _ => 𝒯.pow_mem (hs b) _) (𝒯.pow_mem (hx _) _), ?_⟩
      have e1 : χ c = ∑ I, (∏ b, χ (t.s b) ^ (I b : ℕ)) * χ (a I) ^ p := by
        conv_lhs => rw [ha]
        simp only [map_sum, map_mul, map_prod, map_pow]
      rw [e1, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
      rw [← mul_sub, ← sub_pow_char, norm_mul, norm_pow, pow_succ, pow_mul]
      calc ‖∏ b, χ (t.s b) ^ (I b : ℕ)‖ * ‖χ (a I) - x (a I)‖ ^ p ≤ 1 * (θ ^ p ^ m) ^ p :=
            mul_le_mul (hs1 I) (pow_le_pow_left₀ (norm_nonneg _) (hxc _) p) (by positivity) zero_le_one
        _ = (θ ^ p ^ m) ^ p := one_mul _
  intro c
  rw [← SetLike.mem_coe, ← h𝒯.closure_eq]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hθ
  obtain ⟨x, hx, hxc⟩ := key n c
  refine ⟨x, hx, ?_⟩
  rw [dist_eq_norm]
  calc ‖χ c - x‖ ≤ θ ^ p ^ n := hxc
    _ ≤ θ ^ n := pow_le_pow_of_le_one hθ0 hθ.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
    _ < ε := hn

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
