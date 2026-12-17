import Desingularization.OrthogonalPBasis.RescaledLimitNorm

open Filter Topology

universe u
namespace Desingularization.PowerSeriesHomomorphisms.AsymptoticCone

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} (U : Ultrafilter ℕ)

lemma exists_limitNorm_mul_sub_one_eq_zero (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hpos : 0 < limitNorm t U x) :
    ∃ y, IsExponentiallyBounded t y ∧ limitNorm t U (x * y - 1) = 0 := by
  classical
  set c := limitNorm t U x / 2 with hcdef
  have hc : 0 < c := by positivity
  have hA : ∀ᶠ n in (U : Filter ℕ), c < rescaledNorm t x n :=
    (tendsto_rescaledNorm_limitNorm U ht hx) (Ioi_mem_nhds (half_lt_self hpos))
  have key : ∀ n, c < rescaledNorm t x n → Real.exp (Real.log c * t n) < ‖x n‖ := by
    intro n hn
    have h1 : c ^ t n < (rescaledNorm t x n) ^ t n := Real.rpow_lt_rpow hc.le hn (ht n)
    have h2 : (rescaledNorm t x n) ^ t n = ‖x n‖ := by
      simp only [rescaledNorm]
      rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (ht n).ne', Real.rpow_one]
    rw [Real.rpow_def_of_pos hc] at h1
    rwa [h2] at h1
  let y : ∀ n, H n := fun n => if c < rescaledNorm t x n then (x n)⁻¹ else 1
  have hy : IsExponentiallyBounded t y := by
    refine ⟨max 0 (-Real.log c), fun n => ?_⟩
    by_cases hn : c < rescaledNorm t x n
    · have hk := key n hn
      simp only [y, if_pos hn, norm_inv]
      calc ‖x n‖⁻¹ ≤ (Real.exp (Real.log c * t n))⁻¹ := inv_anti₀ (Real.exp_pos _) hk.le
        _ = Real.exp (-Real.log c * t n) := by rw [← Real.exp_neg, neg_mul]
        _ ≤ Real.exp (max 0 (-Real.log c) * t n) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht n).le)
    · simp only [y, if_neg hn, norm_one]
      exact Real.one_le_exp (mul_nonneg (le_max_left _ _) (ht n).le)
  refine ⟨y, hy, ?_⟩
  rw [limitNorm_congr U ht (isExponentiallyBounded_sub ht (isExponentiallyBounded_mul hx hy) isExponentiallyBounded_one) isExponentiallyBounded_zero, limitNorm_zero U ht]
  filter_upwards [hA] with n hn
  have hk := key n hn
  have hne : x n ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hk; exact absurd hk (not_lt.2 (Real.exp_pos _).le)
  simp only [y, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, if_pos hn,
    mul_inv_cancel₀ hne, sub_self]

lemma limitNorm_eq_of_limitNorm_sub_eq_zero (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : IsExponentiallyBounded t x) (hy : IsExponentiallyBounded t y)
    (h : limitNorm t U (x - y) = 0) : limitNorm t U x = limitNorm t U y := by
  have h1 : limitNorm t U x ≤ limitNorm t U y := by
    have := limitNorm_add_le U ht hy (isExponentiallyBounded_sub ht hx hy)
    rw [add_sub_cancel, h] at this
    exact this.trans (max_le le_rfl (limitNorm_nonneg U ht hy))
  have h2 : limitNorm t U y ≤ limitNorm t U x := by
    have := limitNorm_add_le U ht hx (isExponentiallyBounded_sub ht hy hx)
    rw [add_sub_cancel, ← neg_sub, limitNorm_neg U ht (isExponentiallyBounded_sub ht hx hy), h] at this
    exact this.trans (max_le le_rfl (limitNorm_nonneg U ht hx))
  exact le_antisymm h1 h2

variable (t)

def exponentiallyBoundedSubring (ht : ∀ n, 0 < t n) : Subring (∀ n, H n) where
  carrier := {x | IsExponentiallyBounded t x}
  mul_mem' := isExponentiallyBounded_mul
  one_mem' := isExponentiallyBounded_one
  add_mem' := isExponentiallyBounded_add ht
  zero_mem' := isExponentiallyBounded_zero
  neg_mem' := isExponentiallyBounded_neg

def limitNormKernel (ht : ∀ n, 0 < t n) : Ideal (exponentiallyBoundedSubring (H := H) t ht) where
  carrier := {x | limitNorm t U (x : ∀ n, H n) = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have := limitNorm_add_le U ht a.2 b.2
    rw [ha, hb, max_self] at this
    exact le_antisymm this (limitNorm_nonneg U ht (isExponentiallyBounded_add ht a.2 b.2))
  zero_mem' := limitNorm_zero U ht
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [limitNorm_mul U ht c.2 x.2, hx, mul_zero]

lemma mem_limitNormKernel_iff (ht : ∀ n, 0 < t n) (x : exponentiallyBoundedSubring (H := H) t ht) :
    x ∈ limitNormKernel t U ht ↔ limitNorm t U (x : ∀ n, H n) = 0 := Iff.rfl

instance instIsMaximalLimitNormKernel (ht : ∀ n, 0 < t n) : (limitNormKernel (H := H) t U ht).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_limitNormKernel_iff]; simp [limitNorm_one U ht]
  · intro J x hLe hx hxJ
    rw [mem_limitNormKernel_iff] at hx
    obtain ⟨y, hy, hxy⟩ := exists_limitNorm_mul_sub_one_eq_zero U ht x.2 (lt_of_le_of_ne (limitNorm_nonneg U ht x.2) (Ne.symm hx))
    let y' : exponentiallyBoundedSubring (H := H) t ht := ⟨y, hy⟩
    have hm : x * y' - 1 ∈ limitNormKernel t U ht := hxy
    have : (1 : exponentiallyBoundedSubring (H := H) t ht) = x * y' - (x * y' - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right y' hxJ) (hLe hm)

end Desingularization.PowerSeriesHomomorphisms.AsymptoticCone
