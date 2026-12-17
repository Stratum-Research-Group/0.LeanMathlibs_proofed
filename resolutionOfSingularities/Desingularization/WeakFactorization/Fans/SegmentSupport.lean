import Desingularization.WeakFactorization.Fans.VerticalProjection
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

theorem mem_support_iff {d : ℕ} {S : SimplicialFan d} {x : Fin d → ℚ} : x ∈ S.support ↔ ∃ σ ∈ S.cones, x ∈ rationalCone σ := by
  simp only [SimplicialFan.support, Set.mem_iUnion, exists_prop]

variable {m : ℕ}

theorem mem_support_of_between {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hc : IsToricCobordism S Δ Δ')
    {x y z : Fin (m + 1) → ℚ} (hx : x ∈ S.support) (hy : y ∈ S.support)
    (hyx : projRat y = projRat x) (hzx : projRat z = projRat x) (h1 : heightCoord x ≤ heightCoord z) (h2 : heightCoord z ≤ heightCoord y) : z ∈ S.support := by
  obtain ⟨y₁, hy₁, -, -, hp₁, -, hh₁, -⟩ := (hc.mem_support_iff x).mp hx
  obtain ⟨-, -, y₂, hy₂, -, hp₂, -, hh₂⟩ := (hc.mem_support_iff y).mp hy
  exact (hc.mem_support_iff z).mpr ⟨y₁, hy₁, y₂, hy₂, hp₁.trans hzx.symm,
    hp₂.trans (hyx.trans hzx.symm), hh₁.trans h1, h2.trans hh₂⟩

theorem eq_zero_of_mem_support_of_projRat_eq_zero {S : SimplicialFan (m + 1)} {Δ Δ' : RegularFan m} (hc : IsToricCobordism S Δ Δ')
    {x : Fin (m + 1) → ℚ} (hx : x ∈ S.support) (h : projRat x = 0) : x = 0 := by
  obtain ⟨σ, hσ, hxσ⟩ := (Desingularization.WeakFactorization.Fans.mem_support_iff).mp hx
  exact (hc.eq_zero_of_projRat_eq_neg σ hσ x hxσ x hxσ (by rw [h, neg_zero])).1

theorem finset_exists_uniform_pos {α : Type*} (s : Finset α) (P : α → ℚ → Prop)
    (hmono : ∀ a δ δ', 0 < δ' → δ' ≤ δ → P a δ → P a δ')
    (h : ∀ a ∈ s, ∃ δ > 0, P a δ) : ∃ δ > 0, ∀ a ∈ s, P a δ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨δ₁, hδ₁, hP₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨δ₂, hδ₂, hP₂⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hmono _ _ _ (lt_min hδ₁ hδ₂) (min_le_left _ _) hP₁
    · exact hmono _ _ _ (lt_min hδ₁ hδ₂) (min_le_right _ _) (hP₂ b hb)

private theorem sum_smul_coeff_eq {d : ℕ} {C : Finset (Fin d → ℤ)}
    (hind : LinearIndependent ℚ (fun v : (C : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)))
    {f g : (Fin d → ℤ) → ℚ}
    (h : ∑ v ∈ C, f v • (fun i => (v i : ℚ)) = ∑ v ∈ C, g v • (fun i => (v i : ℚ))) :
    ∀ v ∈ C, f v = g v := by
  have hli : LinearIndepOn ℚ toRatVec (C : Set (Fin d → ℤ)) := hind
  have key := (linearIndepOn_finset_iff.mp hli) (fun v => f v - g v) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h)
  intro v hv
  exact sub_eq_zero.mp (key v hv)

theorem mem_cone_of_approach {d : ℕ} {C : Finset (Fin d → ℤ)}
    (hind : LinearIndependent ℚ (fun v : (C : Set (Fin d → ℤ)) => toRatVec (v : Fin d → ℤ)))
    {x w : Fin d → ℚ} (hn : ∀ δ : ℚ, δ > 0 → ∃ u : ℚ, 0 < u ∧ x + u • w ∈ rationalCone C ∧ u < δ) :
    x ∈ rationalCone C ∧ ∃ s : ℚ, s > 0 ∧ x + s • w ∈ rationalCone C := by
  obtain ⟨u₁, hu₁, hm₁, -⟩ := hn 1 one_pos
  refine ⟨?_, u₁, hu₁, hm₁⟩
  obtain ⟨u₂, hu₂, hm₂, hlt⟩ := hn u₁ hu₁
  rw [rationalCone, Set.mem_ofPred_eq] at hm₁ hm₂
  obtain ⟨c₁, -, he₁⟩ := hm₁
  obtain ⟨c₂, -, he₂⟩ := hm₂
  have hne : u₁ - u₂ ≠ 0 := (sub_pos.mpr hlt).ne'
  obtain ⟨b, hw⟩ : ∃ b : (Fin d → ℤ) → ℚ, w = ∑ v ∈ C, b v • (fun i => (v i : ℚ)) := by
    have h1 : (u₁ - u₂) • w = ∑ v ∈ C, (c₁ v - c₂ v) • (fun i => (v i : ℚ)) := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← he₁, ← he₂]
      abel
    refine ⟨fun v => (u₁ - u₂)⁻¹ * (c₁ v - c₂ v), ?_⟩
    have h2 := congrArg (fun z => (u₁ - u₂)⁻¹ • z) h1
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, Finset.smul_sum] at h2
    exact h2
  obtain ⟨a, hx⟩ : ∃ a : (Fin d → ℤ) → ℚ, x = ∑ v ∈ C, a v • (fun i => (v i : ℚ)) := by
    refine ⟨fun v => c₁ v - u₁ * b v, ?_⟩
    have e : x = (x + u₁ • w) - u₁ • w := (add_sub_cancel_right x (u₁ • w)).symm
    rw [e, he₁, hw, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [smul_smul, ← sub_smul]
  have hcoord : ∀ u : ℚ, ∀ c : (Fin d → ℤ) → ℚ,
      x + u • w = ∑ v ∈ C, c v • (fun i => (v i : ℚ)) → ∀ v ∈ C, c v = a v + u * b v := by
    intro u c hc
    refine sum_smul_coeff_eq hind (f := c) (g := fun v => a v + u * b v) ?_
    rw [← hc, hx, hw, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [smul_smul, add_smul]
  have hnn : ∀ v ∈ C, 0 ≤ a v := by
    intro v hv
    by_contra hneg
    replace hneg : a v < 0 := lt_of_not_ge hneg
    rcases le_or_gt (b v) 0 with hb | hb
    · obtain ⟨u, hu, hm, -⟩ := hn 1 one_pos
      rw [rationalCone, Set.mem_ofPred_eq] at hm
      obtain ⟨c, hc0, hce⟩ := hm
      have e1 := hcoord u c hce v hv
      have e2 := hc0 v
      have e3 : u * b v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le hb
      linarith
    · obtain ⟨u, hu, hm, hlt'⟩ := hn (-a v / b v) (div_pos (neg_pos.mpr hneg) hb)
      rw [rationalCone, Set.mem_ofPred_eq] at hm
      obtain ⟨c, hc0, hce⟩ := hm
      have e1 := hcoord u c hce v hv
      have e2 := hc0 v
      have e3 : u * b v < -a v := by rwa [lt_div_iff₀ hb] at hlt'
      linarith
  rw [rationalCone, Set.mem_ofPred_eq]
  refine ⟨fun v => if v ∈ C then a v else 0, fun v => ?_, ?_⟩
  · by_cases hv : v ∈ C
    · simp only [if_pos hv]; exact hnn v hv
    · simp only [if_neg hv]; exact le_rfl
  · rw [hx]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    simp only [if_pos hv]

theorem exists_cone_containing_segment_start (S : SimplicialFan (m + 1)) {x w : Fin (m + 1) → ℚ} {t₀ : ℚ} (ht₀ : 0 < t₀)
    (hseg : ∀ s, 0 < s → s ≤ t₀ → x + s • w ∈ S.support) :
    ∃ C ∈ S.cones, x ∈ rationalCone C ∧ ∃ s : ℚ, s > 0 ∧ x + s • w ∈ rationalCone C := by
  have key : ∃ C ∈ S.cones, ∀ δ : ℚ, δ > 0 → ∃ u : ℚ, 0 < u ∧ x + u • w ∈ rationalCone C ∧ u < δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨δ, hδ, hall⟩ := finset_exists_uniform_pos S.cones
      (fun C δ => ∀ u : ℚ, 0 < u → x + u • w ∈ rationalCone C → δ ≤ u)
      (fun _ _ _ _ hle hP u hu hm => le_trans hle (hP u hu hm)) hcon
    have hm0 : 0 < min δ t₀ := lt_min hδ ht₀
    have hu : 0 < min δ t₀ / 2 := half_pos hm0
    have hut : min δ t₀ / 2 ≤ t₀ := (half_le_self hm0.le).trans (min_le_right _ _)
    have huδ : min δ t₀ / 2 < δ := (half_lt_self hm0).trans_le (min_le_left _ _)
    obtain ⟨C, hC, hxC⟩ :=
      (Desingularization.WeakFactorization.Fans.mem_support_iff).mp (hseg _ hu hut)
    have := hall C hC _ hu hxC
    linarith
  obtain ⟨C, hC, happ⟩ := key
  exact ⟨C, hC, mem_cone_of_approach (S.linearIndependent C hC) happ⟩

end Desingularization.WeakFactorization.Fans
