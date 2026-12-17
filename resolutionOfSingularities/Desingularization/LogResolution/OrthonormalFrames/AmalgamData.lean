import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
universe u
namespace Desingularization.LogResolution.DeckTransformations.AmalgamationSpan

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  [IsUltrametricDist S]

theorem norm_eq_of_sub_lt {F : Type u} [NormedField F] [IsUltrametricDist F] {a b : F}
    (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : b = a + (-(a - b)) := by ring
  rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact ne_of_gt h),
    norm_neg]
  exact max_eq_left h.le

theorem exists_norm_sub_map_lt_of_immediate {f : E' →+* N} (hImm : ∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖) {d : ℕ} (c : Fin d → N)
    {m : ℝ} (hm : 0 < m) (hc : ∀ i, ‖c i‖ ≤ m) : ∃ g : Fin d → E', ∀ i, ‖c i - f (g i)‖ < m := by
  have key : ∀ i, ∃ g : E', ‖c i - f g‖ < m := by
    intro i
    rcases lt_or_eq_of_le (hc i) with h | h
    · exact ⟨0, by simpa using h⟩
    · have hne : c i ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h
        linarith
      obtain ⟨g, hg⟩ := hImm (c i) hne
      exact ⟨g, h ▸ hg⟩
  choose g hg using key
  exact ⟨g, hg⟩

theorem norm_sum_mul_le {d : ℕ} (f₁ : N →+* S) (hf₁ : ∀ x, ‖f₁ x‖ = ‖x‖) (f₂ : E →+* S)
    (hf₂ : ∀ x, ‖f₂ x‖ = ‖x‖) (b : Fin d → E) (hb : ∀ i, ‖b i‖ ≤ 1) (c : Fin d → N) {r : ℝ}
    (hr : 0 ≤ r) (hc : ∀ i, ‖c i‖ ≤ r) : ‖∑ i, f₁ (c i) * f₂ (b i)‖ ≤ r := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr
  intro i _
  rw [norm_mul, hf₁, hf₂]
  calc ‖c i‖ * ‖b i‖ ≤ r * 1 := mul_le_mul (hc i) (hb i) (norm_nonneg _) hr
    _ = r := mul_one r

end

section
variable {E' E N S : Type u} [NormedField E'] [NormedField E] [NormedField N] [NormedField S]
  [IsUltrametricDist S] [IsUltrametricDist N] {σ : E' →+* E} {f : E' →+* N} {f₁ : N →+* S}
  {f₂ : E →+* S} {d : ℕ} {b : Fin d → E}

structure AmalgamData (σ : E' →+* E) (f : E' →+* N) (f₁ : N →+* S) (f₂ : E →+* S) (b : Fin d → E) : Prop where
  hc : ∀ x, f₁ (f x) = f₂ (σ x)
  hf : ∀ x, ‖f x‖ = ‖x‖
  hf₁ : ∀ x, ‖f₁ x‖ = ‖x‖
  hf₂ : ∀ x, ‖f₂ x‖ = ‖x‖
  exists_norm_sub_map_lt : ∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖
  hb : ∀ i, ‖b i‖ ≤ 1
  horth : ∀ (c : Fin d → E') i, ‖c i‖ ≤ ‖∑ i', σ (c i') * b i'‖

theorem exists_norm_sub_lt_and_le_norm_of_max_coord (D : AmalgamData σ f f₁ f₂ b) (c : Fin d → N) (i0 : Fin d) (h0 : 0 < ‖c i0‖)
    (hmax : ∀ i, ‖c i‖ ≤ ‖c i0‖) :
    ∃ e : E, ‖(∑ i, f₁ (c i) * f₂ (b i)) - f₂ e‖ < ‖c i0‖ ∧ ‖c i0‖ ≤ ‖f₂ e‖ := by
  obtain ⟨g, hg⟩ := exists_norm_sub_map_lt_of_immediate D.exists_norm_sub_map_lt c h0 hmax
  refine ⟨∑ i, σ (g i) * b i, ?_, ?_⟩
  · have hrw : (∑ i, f₁ (c i) * f₂ (b i)) - f₂ (∑ i, σ (g i) * b i) =
        ∑ i, f₁ (c i - f (g i)) * f₂ (b i) := by
      simp only [map_sum, map_mul, ← D.hc, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hrw]
    obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.univ) ⟨i0, Finset.mem_univ _⟩ (fun i => f₁ (c i - f (g i)) * f₂ (b i))
    refine lt_of_le_of_lt hi ?_
    rw [norm_mul, D.hf₁, D.hf₂]
    calc _ ≤ ‖c i - f (g i)‖ * 1 := mul_le_mul_of_nonneg_left (D.hb i) (norm_nonneg _)
      _ < _ := by rw [mul_one]; exact hg i
  · rw [D.hf₂]
    have h1 := D.horth g i0
    have h2 : ‖f (g i0)‖ = ‖c i0‖ := norm_eq_of_sub_lt (hg i0)
    rw [D.hf] at h2
    linarith

theorem le_norm_of_sub_lt {a b : S} {m : ℝ} (h : ‖a - b‖ < m) (hb : m ≤ ‖b‖) : m ≤ ‖a‖ := by
  have hab : a = b + (a - b) := by ring
  rw [hab, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact le_trans hb (le_max_left _ _)

theorem norm_coord_le_norm_sum (D : AmalgamData σ f f₁ f₂ b) (c : Fin d → N) (i : Fin d) :
    ‖c i‖ ≤ ‖∑ i, f₁ (c i) * f₂ (b i)‖ := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖c i‖)
  rcases eq_or_lt_of_le (norm_nonneg (c i0)) with h | h
  · have hle := hi0 i
    rw [← h] at hle
    exact le_trans hle (norm_nonneg _)
  · obtain ⟨e, he1, he2⟩ := exists_norm_sub_lt_and_le_norm_of_max_coord D c i0 h hi0
    exact le_trans (hi0 i) (le_norm_of_sub_lt he1 he2)

theorem exists_norm_sub_lt_norm_sum (D : AmalgamData σ f f₁ f₂ b) (c : Fin d → N) (hx : (∑ i, f₁ (c i) * f₂ (b i)) ≠ 0) :
    ∃ e : E, ‖(∑ i, f₁ (c i) * f₂ (b i)) - f₂ e‖ < ‖∑ i, f₁ (c i) * f₂ (b i)‖ := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · exact absurd (by simp) hx
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => ‖c i‖)
  rcases eq_or_lt_of_le (norm_nonneg (c i0)) with h | h
  · exfalso
    apply hx
    have hz : ∀ i, c i = 0 := fun i => norm_eq_zero.1 (le_antisymm (h ▸ hi0 i) (norm_nonneg _))
    simp [hz]
  · obtain ⟨e, he1, he2⟩ := exists_norm_sub_lt_and_le_norm_of_max_coord D c i0 h hi0
    exact ⟨e, lt_of_lt_of_le he1 (norm_coord_le_norm_sum D c i0)⟩

end
end Desingularization.LogResolution.DeckTransformations.AmalgamationSpan
