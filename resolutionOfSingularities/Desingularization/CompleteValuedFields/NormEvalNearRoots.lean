import Mathlib

open Polynomial

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

section
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]

lemma norm_add_le_max (a b : Ω) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

lemma norm_sub_le_max (a b : Ω) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa using norm_add_le_max a (-b)

lemma norm_add_eq_right {a b : Ω} (h : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  apply le_antisymm
  · exact (norm_add_le_max a b).trans (max_le h.le le_rfl)
  · have h1 : ‖b‖ ≤ max ‖a + b‖ ‖a‖ := by
      have := norm_sub_le_max (a + b) a
      simpa using this
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)

lemma norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have : b = -(a - b) + a := by ring
  rw [this, norm_add_eq_right (by rwa [norm_neg])]

lemma norm_sub_le_max_of_common_point {c c' p : Ω} {ρ ρ' : ℝ} (h : ‖p - c‖ ≤ ρ) (h' : ‖p - c'‖ ≤ ρ') :
    ‖c - c'‖ ≤ max ρ ρ' := by
  have : c - c' = -(p - c) + (p - c') := by ring
  rw [this]
  exact (norm_add_le_max _ _).trans (max_le_max (by rw [norm_neg]; exact h) h')

lemma norm_sub_le_of_le_of_le {x y z : Ω} {ρ : ℝ} (h1 : ‖x - y‖ ≤ ρ) (h2 : ‖y - z‖ ≤ ρ) : ‖x - z‖ ≤ ρ := by
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]; exact (norm_add_le_max _ _).trans (max_le h1 h2)

lemma norm_prod_sub_lt_of_near (y m : Ω) (s : Multiset Ω) (h : ∀ z ∈ s, ‖m - y‖ < ‖z - y‖) :
    ‖(s.map (fun z => m - z)).prod - (s.map (fun z => y - z)).prod‖ <
      ‖(s.map (fun z => y - z)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons.2 (Or.inl rfl))
    have ih := ih (fun z' hz' => h z' (Multiset.mem_cons.2 (Or.inr hz')))
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set P := (s.map (fun z => m - z)).prod
    set Q := (s.map (fun z => y - z)).prod
    have hQ : 0 < ‖Q‖ := lt_of_le_of_lt (norm_nonneg _) ih
    have hyz : ‖y - z‖ = ‖z - y‖ := norm_sub_rev _ _
    have hmz : ‖m - z‖ = ‖y - z‖ := by
      have : m - z = (m - y) + (y - z) := by ring
      rw [this, norm_add_eq_right (by rw [hyz]; exact hz)]
    have hpos : 0 < ‖y - z‖ := by rw [hyz]; exact lt_of_le_of_lt (norm_nonneg _) hz
    have e : (m - z) * P - (y - z) * Q = (m - z) * (P - Q) + (m - y) * Q := by ring
    rw [e, norm_mul (y - z)]
    refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul, hmz]; exact mul_lt_mul_of_pos_left ih hpos
    · rw [norm_mul]; exact mul_lt_mul_of_pos_right (by rw [hyz]; exact hz) hQ

variable [IsAlgClosed Ω]

lemma eval_eq_leadingCoeff_mul_prod_roots (q : Polynomial Ω) (x : Ω) :
    q.eval x = q.leadingCoeff * (q.roots.map (fun z => x - z)).prod := by
  have hq := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q) IsAlgClosed.card_roots_eq_natDegree
  conv_lhs => rw [← hq]
  simp [eval_multiset_prod, Multiset.map_map]

lemma norm_eval_sub_lt_of_near (q : Polynomial Ω) (hq : q ≠ 0) (y m : Ω) (h : ∀ z ∈ q.roots, ‖m - y‖ < ‖z - y‖) :
    ‖q.eval m - q.eval y‖ < ‖q.eval y‖ := by
  rw [eval_eq_leadingCoeff_mul_prod_roots q m, eval_eq_leadingCoeff_mul_prod_roots q y, ← mul_sub, norm_mul, norm_mul]
  have hl : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.2 (leadingCoeff_ne_zero.2 hq)
  exact mul_lt_mul_of_pos_left (norm_prod_sub_lt_of_near y m _ h) hl

end

lemma exists_gt_le_of_forall_lt {α : Type*} (s : Multiset α) (f : α → ℝ) (r : ℝ) (h : ∀ z ∈ s, r < f z) :
    ∃ t, r < t ∧ ∀ z ∈ s, t ≤ f z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨r + 1, by linarith, by simp⟩
  | cons a s ih =>
    obtain ⟨t, ht, hts⟩ := ih (fun z hz => h z (Multiset.mem_cons.2 (Or.inr hz)))
    refine ⟨min t (f a), lt_min ht (h a (Multiset.mem_cons.2 (Or.inl rfl))), fun z hz => ?_⟩
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hts z hz)

section
variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]

lemma exists_radius_norm_eval_sub_lt (q : Polynomial Ω) (hq : q ≠ 0) (y : Ω) (r : ℝ) (hr : ∀ z ∈ q.roots, r < ‖z - y‖) :
    ∃ s, r < s ∧ ∀ m, ‖m - y‖ < s → ‖q.eval m - q.eval y‖ < ‖q.eval y‖ := by
  obtain ⟨t, ht, hts⟩ := exists_gt_le_of_forall_lt q.roots (fun z => ‖z - y‖) r hr
  exact ⟨t, ht, fun m hm => norm_eval_sub_lt_of_near q hq y m fun z hz => lt_of_lt_of_le hm (hts z hz)⟩

lemma exists_mem_approx_eval_div (S : Set Ω) (y : Ω) (r : ℝ) (happrox : ∀ s, r < s → ∃ m ∈ S, ‖y - m‖ < s)
    (g h : Polynomial Ω) (hg : g ≠ 0) (hh : h ≠ 0) (hgr : ∀ z ∈ g.roots, r < ‖z - y‖)
    (hhr : ∀ z ∈ h.roots, r < ‖z - y‖) :
    ∃ m ∈ S, ‖g.eval y / h.eval y - g.eval m / h.eval m‖ < ‖g.eval y / h.eval y‖ := by
  obtain ⟨s1, hs1, H1⟩ := exists_radius_norm_eval_sub_lt g hg y r hgr
  obtain ⟨s2, hs2, H2⟩ := exists_radius_norm_eval_sub_lt h hh y r hhr
  obtain ⟨m, hmS, hm⟩ := happrox (min s1 s2) (lt_min hs1 hs2)
  have hm' : ‖m - y‖ < min s1 s2 := by rwa [norm_sub_rev]
  refine ⟨m, hmS, ?_⟩
  have A := H1 m (lt_of_lt_of_le hm' (min_le_left _ _))
  have B := H2 m (lt_of_lt_of_le hm' (min_le_right _ _))
  set gy := g.eval y; set gm := g.eval m; set hy := h.eval y; set hm2 := h.eval m
  have hhy : 0 < ‖hy‖ := lt_of_le_of_lt (norm_nonneg _) B
  have hgy : 0 < ‖gy‖ := lt_of_le_of_lt (norm_nonneg _) A
  have hhm : ‖hm2‖ = ‖hy‖ := by
    have := norm_eq_of_norm_sub_lt (a := hy) (b := hm2) (by rwa [norm_sub_rev])
    exact this
  have hy0 : hy ≠ 0 := norm_pos_iff.1 hhy
  have hm0 : hm2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hhm; linarith
  have e : gy / hy - gm / hm2 = (gy * (hm2 - hy) - (gm - gy) * hy) / (hy * hm2) := by
    field_simp; ring
  rw [e, norm_div, norm_mul, hhm, norm_div]
  have key : ‖gy * (hm2 - hy) - (gm - gy) * hy‖ < ‖gy‖ * ‖hy‖ := by
    refine lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact mul_lt_mul_of_pos_left B hgy
    · rw [norm_mul]; exact mul_lt_mul_of_pos_right A hhy
  rw [div_lt_div_iff₀ (mul_pos hhy hhy) hhy]
  calc ‖gy * (hm2 - hy) - (gm - gy) * hy‖ * ‖hy‖ < ‖gy‖ * ‖hy‖ * ‖hy‖ :=
        mul_lt_mul_of_pos_right key hhy
    _ = ‖gy‖ * (‖hy‖ * ‖hy‖) := by ring

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension
