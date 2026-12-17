import Mathlib
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  (U : Ultrafilter ι)

def bound (x : ∀ a, H a) : Prop := ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C

noncomputable def norm (x : ∀ a, H a) : ℝ := limUnder (U : Filter ι) (fun a => ‖x a‖)

lemma tendsto_norm {x : ∀ a, H a} (hx : bound x) :
    Tendsto (fun a => ‖x a‖) U (𝓝 (norm U x)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨C, hC⟩ := hx
  have hle : (↑(U.map (fun a => ‖x a‖)) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.univ_mem' fun a => ⟨norm_nonneg _, hC a⟩
  obtain ⟨b, -, hb⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map (fun a => ‖x a‖)) hle
  exact ⟨b, by rw [Ultrafilter.coe_map] at hb; exact hb⟩

lemma norm_eq {x : ∀ a, H a} (hx : bound x) {b : ℝ}
    (h : Tendsto (fun a => ‖x a‖) U (𝓝 b)) : norm U x = b :=
  tendsto_nhds_unique (tendsto_norm U hx) h

lemma isBounded_zero : bound (0 : ∀ a, H a) := ⟨0, fun a => by simp⟩

lemma isBounded_one : bound (1 : ∀ a, H a) := ⟨1, fun a => by simp⟩

lemma isBounded_neg {x : ∀ a, H a} (hx : bound x) : bound (-x) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨C, fun a => by rw [Pi.neg_apply, norm_neg]; exact hC a⟩

lemma isBounded_add {x y : ∀ a, H a} (hx : bound x) (hy : bound y) : bound (x + y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨max C D, fun a => ?_⟩
  rw [Pi.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hC a) (hD a))

lemma isBounded_mul {x y : ∀ a, H a} (hx : bound x) (hy : bound y) : bound (x * y) := by
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, hD⟩ := hy
  refine ⟨C * D, fun a => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC a) (hD a) (norm_nonneg _) ((norm_nonneg _).trans (hC a))

lemma isBounded_sub {x y : ∀ a, H a} (hx : bound x) (hy : bound y) : bound (x - y) := by
  rw [sub_eq_add_neg]; exact isBounded_add hx (isBounded_neg hy)

lemma norm_mul {x y : ∀ a, H a} (hx : bound x) (hy : bound y) : norm U (x * y) = norm U x * norm U y :=
  norm_eq U (isBounded_mul hx hy) (((tendsto_norm U hx).mul (tendsto_norm U hy)).congr
    fun a => by simp [_root_.norm_mul])

lemma norm_add_le {x y : ∀ a, H a} (hx : bound x) (hy : bound y) : norm U (x + y) ≤ max (norm U x) (norm U y) :=
  le_of_tendsto_of_tendsto (tendsto_norm U (isBounded_add hx hy))
    ((tendsto_norm U hx).max (tendsto_norm U hy))
    (Eventually.of_forall fun a => IsUltrametricDist.norm_add_le_max (x a) (y a))

lemma norm_nonneg {x : ∀ a, H a} (hx : bound x) : 0 ≤ norm U x :=
  ge_of_tendsto (tendsto_norm U hx) (Eventually.of_forall fun a => _root_.norm_nonneg _)

lemma norm_one : norm U (1 : ∀ a, H a) = 1 :=
  norm_eq U isBounded_one (tendsto_const_nhds.congr fun a => by simp)

lemma norm_zero : norm U (0 : ∀ a, H a) = 0 :=
  norm_eq U isBounded_zero (tendsto_const_nhds.congr fun a => by simp)

lemma norm_neg {x : ∀ a, H a} (hx : bound x) : norm U (-x) = norm U x :=
  norm_eq U (isBounded_neg hx) ((tendsto_norm U hx).congr fun a => by simp)

lemma norm_congr {x y : ∀ a, H a} (hx : bound x) (hy : bound y)
    (h : ∀ᶠ a in (U : Filter ι), x a = y a) : norm U x = norm U y :=
  (norm_eq U hy ((tendsto_norm U hx).congr' (h.mono fun a ha => by simp only [ha]))).symm

lemma norm_inv {x : ∀ a, H a} (hx : bound x) (hpos : 0 < norm U x) :
    ∃ y, bound y ∧ norm U (x * y - 1) = 0 := by
  classical
  set c := norm U x / 2 with hcdef
  have hc : 0 < c := by positivity
  have hA : ∀ᶠ a in (U : Filter ι), c < ‖x a‖ :=
    (tendsto_norm U hx) (Ioi_mem_nhds (half_lt_self hpos))
  let y : ∀ a, H a := fun a => if c < ‖x a‖ then (x a)⁻¹ else 1
  have hy : bound y := by
    refine ⟨max 1 c⁻¹, fun a => ?_⟩
    by_cases ha : c < ‖x a‖
    · simp only [y, if_pos ha, _root_.norm_inv]
      exact (inv_anti₀ hc ha.le).trans (le_max_right _ _)
    · simp only [y, if_neg ha, NormOneClass.norm_one]
      exact le_max_left _ _
  refine ⟨y, hy, ?_⟩
  rw [norm_congr U (isBounded_sub (isBounded_mul hx hy) isBounded_one) isBounded_zero, norm_zero U]
  filter_upwards [hA] with a ha
  have hne : x a ≠ 0 := by
    intro h0; rw [h0, _root_.norm_zero] at ha; exact absurd ha (not_lt.2 hc.le)
  simp only [y, Pi.sub_apply, Pi.mul_apply, Pi.one_apply, Pi.zero_apply, if_pos ha,
    mul_inv_cancel₀ hne, sub_self]

lemma norm_eq_of_sub {x y : ∀ a, H a} (hx : bound x) (hy : bound y)
    (h : norm U (x - y) = 0) : norm U x = norm U y := by
  have h1 : norm U x ≤ norm U y := by
    have := norm_add_le U hy (isBounded_sub hx hy)
    rw [add_sub_cancel, h] at this
    exact this.trans (max_le le_rfl (norm_nonneg U hy))
  have h2 : norm U y ≤ norm U x := by
    have := norm_add_le U hx (isBounded_sub hy hx)
    rw [add_sub_cancel, ← neg_sub, norm_neg U (isBounded_sub hx hy), h] at this
    exact this.trans (max_le le_rfl (norm_nonneg U hx))
  exact le_antisymm h1 h2

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UltraproductField
