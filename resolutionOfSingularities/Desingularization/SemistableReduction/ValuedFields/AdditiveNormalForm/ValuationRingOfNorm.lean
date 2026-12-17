import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.BoundedElementNorm
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UltrametricQuotientNorm

variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} (U : Ultrafilter ℕ)

lemma norm_inv (ht : ∀ n, 0 < t n) {x : ∀ n, H n} (hx : HasBound t x) (hpos : 0 < norm t U x) :
    ∃ y, HasBound t y ∧ norm t U (x * y - 1) = 0 := by
  classical
  set c := norm t U x / 2 with hcdef
  have hc : 0 < c := by positivity
  have hA : ∀ᶠ n in (U : Filter ℕ), c < map t x n :=
    (tendsto_norm U ht hx) (Ioi_mem_nhds (half_lt_self hpos))
  have key : ∀ n, c < map t x n → Real.exp (Real.log c * t n) < ‖x n‖ := by
    intro n hn
    have h1 : c ^ t n < (map t x n) ^ t n := Real.rpow_lt_rpow hc.le hn (ht n)
    have h2 : (map t x n) ^ t n = ‖x n‖ := by
      simp only [map]
      rw [← Real.rpow_mul (_root_.norm_nonneg _), one_div_mul_cancel (ht n).ne', Real.rpow_one]
    rw [Real.rpow_def_of_pos hc] at h1
    rwa [h2] at h1
  let y : ∀ n, H n := fun n => if c < map t x n then (x n)⁻¹ else 1
  have hy : HasBound t y := by
    refine ⟨max 0 (-Real.log c), fun n => ?_⟩
    by_cases hn : c < map t x n
    · have hk := key n hn
      have hpos' : 0 < ‖x n‖ := (Real.exp_pos _).trans hk
      simp only [y, if_pos hn, _root_.norm_inv]
      calc ‖x n‖⁻¹ ≤ (Real.exp (Real.log c * t n))⁻¹ := inv_anti₀ (Real.exp_pos _) hk.le
        _ = Real.exp (-Real.log c * t n) := by rw [← Real.exp_neg, neg_mul]
        _ ≤ Real.exp (max 0 (-Real.log c) * t n) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (ht n).le)
    · simp only [y, if_neg hn, NormOneClass.norm_one]
      exact Real.one_le_exp (mul_nonneg (le_max_left _ _) (ht n).le)
  refine ⟨y, hy, ?_⟩
  rw [norm_congr U ht (bounded_sub ht (bounded_mul hx hy) bounded_one) bounded_zero, norm_zero U ht]
  filter_upwards [hA] with n hn
  have hk := key n hn
  have hne : x n ≠ 0 := by
    intro h0; rw [h0, _root_.norm_zero] at hk; exact absurd hk (not_lt.2 (Real.exp_pos _).le)
  simp only [y, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, if_pos hn,
    mul_inv_cancel₀ hne, sub_self]

lemma norm_eq_of_sub (ht : ∀ n, 0 < t n) {x y : ∀ n, H n} (hx : HasBound t x) (hy : HasBound t y)
    (h : norm t U (x - y) = 0) : norm t U x = norm t U y := by
  have h1 : norm t U x ≤ norm t U y := by
    have := norm_add_le U ht hy (bounded_sub ht hx hy)
    rw [add_sub_cancel, h] at this
    exact this.trans (max_le le_rfl (norm_nonneg U ht hy))
  have h2 : norm t U y ≤ norm t U x := by
    have := norm_add_le U ht hx (bounded_sub ht hy hx)
    rw [add_sub_cancel, ← neg_sub, norm_neg U ht (bounded_sub ht hx hy), h] at this
    exact this.trans (max_le le_rfl (norm_nonneg U ht hx))
  exact le_antisymm h1 h2

variable (t)

def valuationRing (ht : ∀ n, 0 < t n) : Subring (∀ n, H n) where
  carrier := {x | HasBound t x}
  mul_mem' := bounded_mul
  one_mem' := bounded_one
  add_mem' := bounded_add ht
  zero_mem' := bounded_zero
  neg_mem' := bounded_neg

def valuationIdeal (ht : ∀ n, 0 < t n) : Ideal (valuationRing (H := H) t ht) where
  carrier := {x | norm t U (x : ∀ n, H n) = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    have := norm_add_le U ht a.2 b.2
    rw [ha, hb, max_self] at this
    exact le_antisymm this (norm_nonneg U ht (bounded_add ht a.2 b.2))
  zero_mem' := norm_zero U ht
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul] at *
    rw [norm_mul U ht c.2 x.2, hx, mul_zero]

lemma mem_ideal_iff (ht : ∀ n, 0 < t n) (x : valuationRing (H := H) t ht) :
    x ∈ valuationIdeal t U ht ↔ norm t U (x : ∀ n, H n) = 0 := Iff.rfl

instance instIsMaximalValuationIdeal (ht : ∀ n, 0 < t n) : (valuationIdeal (H := H) t U ht).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_ideal_iff]; simp [norm_one U ht]
  · intro J x hIdealLe hx hxJ
    rw [mem_ideal_iff] at hx
    obtain ⟨y, hy, hxy⟩ := norm_inv U ht x.2 (lt_of_le_of_ne (norm_nonneg U ht x.2) (Ne.symm hx))
    let y' : valuationRing (H := H) t ht := ⟨y, hy⟩
    have hm : x * y' - 1 ∈ valuationIdeal t U ht := hxy
    have : (1 : valuationRing (H := H) t ht) = x * y' - (x * y' - 1) := by ring
    rw [this]
    exact J.sub_mem (J.mul_mem_right y' hxJ) (hIdealLe hm)

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.UltrametricQuotientNorm
