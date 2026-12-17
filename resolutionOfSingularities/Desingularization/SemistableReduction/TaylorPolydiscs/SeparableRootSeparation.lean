import Desingularization.SemistableReduction.TaylorPolydiscs.UltralimitField
open Polynomial Finset

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates

lemma norm_pow_le_pow_of_norm_le {H : Type*} [NormedField H] {x : H} {M : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M)
    {i n : ℕ} (hi : i ≤ n) : ‖x ^ i‖ ≤ M ^ n := by
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx i).trans (pow_le_pow_right₀ hM hi)

lemma norm_eval_le_sum_norm_coeff_mul_pow {H : Type*} [NormedField H] (p : H[X]) {n : ℕ} (hn : p.natDegree < n) {x : H}
    {M : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) : ‖p.eval x‖ ≤ (∑ i ∈ range n, ‖p.coeff i‖) * M ^ n := by
  rw [eval_eq_sum_range' hn, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_pow_of_norm_le hM hx (Finset.mem_range.1 hi).le) (norm_nonneg _)

lemma norm_pow_sub_pow_le {H : Type*} [NormedField H] {x y : H} {M : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) {k n : ℕ} (hk : k ≤ n) : ‖x ^ k - y ^ k‖ ≤ n * M ^ n * ‖x - y‖ := by
  have hM0 : 0 ≤ M := by linarith
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ i ∈ range k, x ^ i * y ^ (k - 1 - i)‖ ≤ ∑ i ∈ range k, M ^ n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [norm_mul]
        calc ‖x ^ i‖ * ‖y ^ (k - 1 - i)‖ ≤ M ^ i * M ^ (k - 1 - i) :=
              mul_le_mul (norm_pow_le_pow_of_norm_le hM hx le_rfl) (norm_pow_le_pow_of_norm_le hM hy le_rfl) (norm_nonneg _)
                (pow_nonneg hM0 _)
          _ = M ^ (k - 1) := by rw [← pow_add]; congr 1; omega
          _ ≤ M ^ n := pow_le_pow_right₀ hM (by omega)
    _ = k * M ^ n := by simp
    _ ≤ n * M ^ n := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (pow_nonneg hM0 _)

lemma norm_derivative_eval_le_of_two_roots {H : Type*} [NormedField H] (g : H[X]) {n : ℕ} (hn : g.natDegree < n) {x y : H}
    {M : ℝ} (hM : 1 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hgx : g.eval x = 0) (hgy : g.eval y = 0)
    (hxy : x ≠ y) :
    ‖g.derivative.eval x‖ ≤ (∑ i ∈ range n, ‖g.coeff i‖) * (n * (n * M ^ n * M ^ n)) * ‖x - y‖ := by
  have hM0 : 0 ≤ M := by linarith
  have h0 : ∑ i ∈ range n, g.coeff i * ∑ k ∈ range i, y ^ k * x ^ (i - 1 - k) = 0 := by
    have h1 : (∑ i ∈ range n, g.coeff i * ∑ k ∈ range i, y ^ k * x ^ (i - 1 - k)) * (y - x) = 0 := by
      rw [Finset.sum_mul]
      simp_rw [mul_assoc, geom_sum₂_mul, mul_sub]
      rw [Finset.sum_sub_distrib, ← eval_eq_sum_range' hn, ← eval_eq_sum_range' hn, hgx, hgy,
        sub_zero]
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h).symm hxy
  have hd : g.derivative.eval x =
      ∑ i ∈ range n, g.coeff i * ∑ k ∈ range i, (x ^ k - y ^ k) * x ^ (i - 1 - k) := by
    rw [derivative_eval, sum_over_range' _ (fun _ => by simp) n hn, ← sub_zero (∑ a ∈ range n, _),
      ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, geom_sum₂_self]
    ring
  rw [hd, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := (Finset.mem_range.1 hi).le
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖∑ k ∈ range i, (x ^ k - y ^ k) * x ^ (i - 1 - k)‖
        ≤ ∑ k ∈ range i, n * M ^ n * ‖x - y‖ * M ^ n := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          have hk' := (Finset.mem_range.1 hk).le
          rw [norm_mul]
          exact mul_le_mul (norm_pow_sub_pow_le hM hx hy (hk'.trans hi'))
            (norm_pow_le_pow_of_norm_le hM hx (by omega)) (norm_nonneg _) (by positivity)
    _ = i * (n * M ^ n * ‖x - y‖ * M ^ n) := by simp
    _ ≤ n * (n * M ^ n * ‖x - y‖ * M ^ n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
    _ = n * (n * M ^ n * M ^ n) * ‖x - y‖ := by ring

theorem exists_pos_le_norm_sub_of_separable_root {F : Type u} [NormedField F] (f : F[X]) (hf : f.Separable) (b : F) (hb : f.eval b = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : Type u) [NormedField H] (T₁ T₂ : F →+* H), (∀ x, ‖T₁ x‖ = ‖x‖) →
      (∀ x, ‖T₂ x‖ = ‖x‖) → f.map T₁ = f.map T₂ → T₁ b ≠ T₂ b → δ ≤ ‖T₁ b - T₂ b‖ := by
  obtain ⟨A, B, hAB⟩ := hf
  set M : ℝ := max 1 ‖b‖ with hMdef
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := by linarith
  set n := max f.natDegree B.natDegree + 1 with hn
  set K₁ := (∑ i ∈ range n, ‖B.coeff i‖) * M ^ n with hK₁d
  set K₂ := (∑ i ∈ range n, ‖f.coeff i‖) * (n * (n * M ^ n * M ^ n)) with hK₂d
  have hK₁ : 0 ≤ K₁ := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg hM0 _)
  have hK₂ : 0 ≤ K₂ := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  refine ⟨1 / ((K₁ + 1) * (K₂ + 1)), by positivity, fun H _ T₁ T₂ h₁ h₂ hmap hne => ?_⟩
  have hgn : (f.map T₁).natDegree < n := natDegree_map_le.trans_lt (by omega)
  have hBn : (B.map T₁).natDegree < n := natDegree_map_le.trans_lt (by omega)
  have hr : ‖T₁ b‖ ≤ M := by rw [h₁]; exact le_max_right _ _
  have hr' : ‖T₂ b‖ ≤ M := by rw [h₂]; exact le_max_right _ _
  have hg1 : (f.map T₁).eval (T₁ b) = 0 := by rw [eval_map, eval₂_hom, hb, map_zero]
  have hg2 : (f.map T₁).eval (T₂ b) = 0 := by rw [hmap, eval_map, eval₂_hom, hb, map_zero]
  have hone : (B.map T₁).eval (T₁ b) * (f.map T₁).derivative.eval (T₁ b) = 1 := by
    have := congrArg (fun q => (q.map T₁).eval (T₁ b)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
      eval_one, ← Polynomial.derivative_map] at this
    rwa [hg1, mul_zero, zero_add] at this
  have hB : ‖(B.map T₁).eval (T₁ b)‖ ≤ K₁ := by
    refine (norm_eval_le_sum_norm_coeff_mul_pow _ hBn hM hr).trans (le_of_eq ?_)
    simp [coeff_map, h₁, K₁]
  have hD : ‖(f.map T₁).derivative.eval (T₁ b)‖ ≤ K₂ * ‖T₁ b - T₂ b‖ := by
    refine (norm_derivative_eval_le_of_two_roots _ hgn hM hr hr' hg1 hg2 hne).trans (le_of_eq ?_)
    simp [coeff_map, h₁, K₂]
  have key : 1 ≤ K₁ * (K₂ * ‖T₁ b - T₂ b‖) := by
    calc (1 : ℝ) = ‖(B.map T₁).eval (T₁ b)‖ * ‖(f.map T₁).derivative.eval (T₁ b)‖ := by
          rw [← norm_mul, hone, norm_one]
      _ ≤ K₁ * (K₂ * ‖T₁ b - T₂ b‖) := mul_le_mul hB hD (norm_nonneg _) hK₁
  rw [div_le_iff₀ (by positivity)]
  have hd := norm_nonneg (T₁ b - T₂ b)
  nlinarith [mul_nonneg hK₁ hd, mul_nonneg hK₂ hd]

end Desingularization.SemistableReduction.UniversalPolydiscs.RootNormEstimates
