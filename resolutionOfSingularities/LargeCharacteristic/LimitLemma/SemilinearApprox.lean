import LargeCharacteristic.LimitLemma.SemilinearFrobenius

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

theorem semilinearApprox_exists {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k) {a : ℝ}
    {f : MvPowerSeries σ k} (hf : f ∈ C.ideal a) (M : ℕ) :
    ∃ (L : ℕ) (b : Fin L → MvPolynomial σ k) (β : Fin L → σ →₀ ℕ),
      (∀ l, a ≤ exponentWeight C.w (β l)) ∧
      f - ∑ l, (b l : MvPowerSeries σ k) *
        ∏ s, ((truncTotal M (C.Y s) : MvPolynomial σ k) : MvPowerSeries σ k) ^ (β l s) ∈
        AdicSubst.varIdeal σ k ^ M := by
  classical
  obtain ⟨L, c, g, hfg⟩ := Submodule.mem_span_set'.mp hf
  choose β hβ hβg using fun l => (g l).2
  refine ⟨L, fun l => truncTotal M (c l), β, hβ, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hfg, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_mul, map_mul, map_mul, ← hβg l]
  have hc : Ideal.Quotient.mk (AdicSubst.varIdeal σ k ^ M) (c l) =
      Ideal.Quotient.mk (AdicSubst.varIdeal σ k ^ M) (truncTotal M (c l) : MvPowerSeries σ k) :=
    Ideal.Quotient.eq.mpr (AdicSubst.sub_truncTotal_mem M (c l))
  rw [hc]
  congr 1
  unfold familyMonomial
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_pow, map_pow, Ideal.Quotient.eq.mpr (AdicSubst.sub_truncTotal_mem M (C.Y s))]

theorem semilinearApprox_weight {σ : Type*} [Fintype σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (q : ℕ)
    (hq : 0 < q) (β : σ →₀ ℕ) {a : ℝ} (ha : a ≤ exponentWeight w β) :
    (a - ((q : ℝ) - 1) * ∑ s, w s) / q ≤ ∑ s, ((β s / q : ℕ) : ℝ) * w s := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hqr]
  have h1 : ∀ s, (β s : ℝ) * w s ≤ q * (((β s / q : ℕ) : ℝ) * w s) + ((q : ℝ) - 1) * w s := by
    intro s
    have hdiv : (β s : ℝ) = q * ((β s / q : ℕ) : ℝ) + ((β s % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (β s) q).symm
    have hmod : ((β s % q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
      have h2 : β s % q + 1 ≤ q := Nat.mod_lt (β s) hq
      have h3 : ((β s % q : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast h2
      linarith
    rw [hdiv]
    nlinarith [hw s]
  have h2 : exponentWeight w β ≤
      ∑ s, (q * (((β s / q : ℕ) : ℝ) * w s) + ((q : ℝ) - 1) * w s) :=
    Finset.sum_le_sum fun s _ => h1 s
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  linarith

end LimitLemma

end LargeCharacteristic

end
