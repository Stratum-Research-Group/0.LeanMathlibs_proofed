import Mathlib

open Filter Topology

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  (U : Ultrafilter ι)

def IsBoundedFamily (x : ∀ a, H a) : Prop := ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C

noncomputable def ultralimitNorm (x : ∀ a, H a) : ℝ := limUnder (U : Filter ι) (fun a => ‖x a‖)

lemma tendsto_norm_ultralimitNorm {x : ∀ a, H a} (hx : IsBoundedFamily x) :
    Tendsto (fun a => ‖x a‖) U (𝓝 (ultralimitNorm U x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C, hC⟩ := hx
  have hle : (↑(U.map (fun a => ‖x a‖)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun a => ⟨norm_nonneg _, hC a⟩
  obtain ⟨b, -, hb⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (fun a => ‖x a‖)) hle
  exact ⟨b, by rw [Ultrafilter.coe_map] at hb; exact hb⟩

lemma ultralimitNorm_eq_of_tendsto {x : ∀ a, H a} (hx : IsBoundedFamily x) {b : ℝ}
    (h : Tendsto (fun a => ‖x a‖) U (𝓝 b)) : ultralimitNorm U x = b :=
  tendsto_nhds_unique (tendsto_norm_ultralimitNorm U hx) h

lemma isBoundedFamily_zero : IsBoundedFamily (0 : ∀ a, H a) := ⟨0, fun a => by simp⟩

lemma isBoundedFamily_one : IsBoundedFamily (1 : ∀ a, H a) := ⟨1, fun a => by simp⟩

lemma isBoundedFamily_neg {x : ∀ a, H a} (hx : IsBoundedFamily x) : IsBoundedFamily (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun a => by rw [Pi.neg_apply, norm_neg]; exact hC a⟩

lemma isBoundedFamily_add {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : IsBoundedFamily (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨max C D, fun a => ?_⟩
  rw [Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hC a) (hD a))

lemma isBoundedFamily_mul {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : IsBoundedFamily (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨C * D, fun a => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC a) (hD a) (norm_nonneg _) ((norm_nonneg _).trans (hC a))

lemma isBoundedFamily_sub {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : IsBoundedFamily (x - y) := by
  rw [sub_eq_add_neg]; exact isBoundedFamily_add hx (isBoundedFamily_neg hy)

lemma ultralimitNorm_mul {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : ultralimitNorm U (x * y) = ultralimitNorm U x * ultralimitNorm U y :=
  ultralimitNorm_eq_of_tendsto U (isBoundedFamily_mul hx hy) (((tendsto_norm_ultralimitNorm U hx).mul (tendsto_norm_ultralimitNorm U hy)).congr
    fun a => by simp [norm_mul])

lemma ultralimitNorm_add_le_max {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y) : ultralimitNorm U (x + y) ≤ max (ultralimitNorm U x) (ultralimitNorm U y) :=
  le_of_tendsto_of_tendsto (tendsto_norm_ultralimitNorm U (isBoundedFamily_add hx hy))
    ((tendsto_norm_ultralimitNorm U hx).max (tendsto_norm_ultralimitNorm U hy))
    (Eventually.of_forall fun a => IsUltrametricDist.norm_add_le_max (x a) (y a))

lemma ultralimitNorm_nonneg {x : ∀ a, H a} (hx : IsBoundedFamily x) : 0 ≤ ultralimitNorm U x :=
  ge_of_tendsto (tendsto_norm_ultralimitNorm U hx) (Eventually.of_forall fun a => norm_nonneg _)

lemma ultralimitNorm_one : ultralimitNorm U (1 : ∀ a, H a) = 1 :=
  ultralimitNorm_eq_of_tendsto U isBoundedFamily_one (tendsto_const_nhds.congr fun a => by simp)

lemma ultralimitNorm_zero : ultralimitNorm U (0 : ∀ a, H a) = 0 :=
  ultralimitNorm_eq_of_tendsto U isBoundedFamily_zero (tendsto_const_nhds.congr fun a => by simp)

lemma ultralimitNorm_neg {x : ∀ a, H a} (hx : IsBoundedFamily x) : ultralimitNorm U (-x) = ultralimitNorm U x :=
  ultralimitNorm_eq_of_tendsto U (isBoundedFamily_neg hx) ((tendsto_norm_ultralimitNorm U hx).congr fun a => by simp)

lemma ultralimitNorm_congr_of_eventuallyEq {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y)
    (h : ∀ᶠ a in (U : Filter ι), x a = y a) : ultralimitNorm U x = ultralimitNorm U y :=
  (ultralimitNorm_eq_of_tendsto U hy ((tendsto_norm_ultralimitNorm U hx).congr' (h.mono fun a ha => by simp only [ha]))).symm

lemma exists_inverse_of_ultralimitNorm_pos {x : ∀ a, H a} (hx : IsBoundedFamily x) (hpos : 0 < ultralimitNorm U x) :
    ∃ y, IsBoundedFamily y ∧ ultralimitNorm U (x * y - 1) = 0 := by
  classical
  set c := ultralimitNorm U x / 2 with hcdef
  have hc : 0 < c := by positivity
  have hA : ∀ᶠ a in (U : Filter ι), c < ‖x a‖ :=
    (tendsto_norm_ultralimitNorm U hx) (Ioi_mem_nhds (half_lt_self hpos))
  let y : ∀ a, H a := fun a => if c < ‖x a‖ then (x a)⁻¹ else 1
  have hy : IsBoundedFamily y := by
    refine ⟨max 1 c⁻¹, fun a => ?_⟩
    by_cases ha : c < ‖x a‖
    · simp only [y, if_pos ha, norm_inv]
      exact (inv_anti₀ hc ha.le).trans (le_max_right _ _)
    · simp only [y, if_neg ha, norm_one]
      exact le_max_left _ _
  refine ⟨y, hy, ?_⟩
  rw [ultralimitNorm_congr_of_eventuallyEq U (isBoundedFamily_sub (isBoundedFamily_mul hx hy) isBoundedFamily_one) isBoundedFamily_zero, ultralimitNorm_zero U]
  filter_upwards [hA] with a ha
  have hne : x a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha; exact absurd ha (not_lt.2 hc.le)
  simp only [y, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, if_pos ha,
    mul_inv_cancel₀ hne, sub_self]

lemma ultralimitNorm_eq_of_ultralimitNorm_sub_eq_zero {x y : ∀ a, H a} (hx : IsBoundedFamily x) (hy : IsBoundedFamily y)
    (h : ultralimitNorm U (x - y) = 0) : ultralimitNorm U x = ultralimitNorm U y := by
  have h1 : ultralimitNorm U x ≤ ultralimitNorm U y := by
    have := ultralimitNorm_add_le_max U hy (isBoundedFamily_sub hx hy)
    rw [add_sub_cancel, h] at this
    exact this.trans (max_le le_rfl (ultralimitNorm_nonneg U hy))
  have h2 : ultralimitNorm U y ≤ ultralimitNorm U x := by
    have := ultralimitNorm_add_le_max U hx (isBoundedFamily_sub hy hx)
    rw [add_sub_cancel, ← neg_sub, ultralimitNorm_neg U (isBoundedFamily_sub hx hy), h] at this
    exact this.trans (max_le le_rfl (ultralimitNorm_nonneg U hx))
  exact le_antisymm h1 h2

end Desingularization.Ultralimits.UltralimitNorm
