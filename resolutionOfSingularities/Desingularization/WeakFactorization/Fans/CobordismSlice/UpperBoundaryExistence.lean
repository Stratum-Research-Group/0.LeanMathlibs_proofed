import Desingularization.WeakFactorization.Fans.CobordismSlice.UpperBoundary
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} {a : ℚ}

theorem exists_independent_cone_above (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a) (z : Fin m → ℚ) :
    ∀ n, ∀ τ ∈ S.cones, τ.card = n → ∀ y ∈ rationalCone τ, projRat y = z →
      ∃ c, (c ∈ S.support ∧ projRat c = z ∧ ∃ κ ∈ S.cones, ProjectionIndependent κ ∧ c ∈ rationalCone κ) ∧ heightShiftedFunction F a y ≤ heightShiftedFunction F a c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ hτ hcard y hy hyz
  by_cases hi : ProjectionIndependent τ
  · exact ⟨y, ⟨_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_support.2 ⟨τ, hτ, hy⟩, hyz, τ, hτ, hi, hy⟩, le_rfl⟩
  obtain ⟨ℓ, hℓ⟩ := hF.linear_on_cones τ hτ
  obtain ⟨e, he⟩ := _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.vertical_mem_span hτ hi
  obtain ⟨d, hd_def⟩ : ∃ d, d = ℓ vertical - a := ⟨_, rfl⟩
  have hd : d ≠ 0 := by rw [hd_def]; exact sub_ne_zero.2 (_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.vertical_slope_ne hw hτ hi hℓ)
  obtain ⟨c, hc0, hcy⟩ := _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_cone.1 hy
  obtain ⟨f, hf⟩ : ∃ f : (Fin (m + 1) → ℤ) → ℚ, f = fun v => d * e v := ⟨_, rfl⟩
  have hw_sum : d • (vertical : Fin (m + 1) → ℚ) = ∑ v ∈ τ, f v • toRatVec v := by
    rw [he, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hf, smul_smul]
  have hP : ∃ v ∈ τ, f v < 0 := by
    by_contra hneg
    push Not at hneg
    have hmem : d • (vertical : Fin (m + 1) → ℚ) ∈ rationalCone τ := by
      refine _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_cone.2 ⟨fun v => max (f v) 0, fun v => le_max_right _ _, ?_⟩
      rw [hw_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [max_eq_left (hneg v hv)]
    have h0 := (hc.eq_zero_of_projRat_eq_neg τ hτ _ hmem _ hmem (by
      rw [_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.projection_smul, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.projection_vertical, smul_zero, neg_zero])).1
    have hh : heightCoord (d • (vertical : Fin (m + 1) → ℚ)) = d := by
      rw [_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.height_smul, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.height_vertical, mul_one]
    rw [h0] at hh
    exact hd (by rw [← hh]; rfl)
  obtain ⟨v0, hv0, hv0min⟩ := (τ.filter (fun v => f v < 0)).exists_min_image (fun v => c v / (-f v))
    (by obtain ⟨v, hv, hfv⟩ := hP; exact ⟨v, Finset.mem_filter.2 ⟨hv, hfv⟩⟩)
  rw [Finset.mem_filter] at hv0
  obtain ⟨t, ht⟩ : ∃ t, t = c v0 / (-f v0) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (hc0 v0) (by linarith [hv0.2])
  have hcoef : ∀ v ∈ τ, 0 ≤ c v + t * f v := by
    intro v hv
    by_cases hfv : f v < 0
    · have hle : t ≤ c v / (-f v) := ht ▸ hv0min v (Finset.mem_filter.2 ⟨hv, hfv⟩)
      have hpos : 0 < -f v := by linarith
      rw [le_div_iff₀ hpos] at hle
      linarith
    · push Not at hfv
      have := mul_nonneg ht0 hfv
      linarith [hc0 v]
  have hcoef0 : c v0 + t * f v0 = 0 := by
    have hf0 : f v0 ≠ 0 := ne_of_lt hv0.2
    rw [ht]
    field_simp
    ring
  have hy'sum : y + t • (d • (vertical : Fin (m + 1) → ℚ)) = ∑ v ∈ τ, (c v + t * f v) • toRatVec v := by
    rw [hw_sum, hcy, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_smul, add_smul]
  have hmem' : y + t • (d • (vertical : Fin (m + 1) → ℚ)) ∈ rationalCone (τ.erase v0) := by
    refine _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_cone.2 ⟨fun v => max (c v + t * f v) 0, fun v => le_max_right _ _, ?_⟩
    rw [hy'sum, ← Finset.sum_erase τ (f := fun v => (c v + t * f v) • toRatVec v) (a := v0)
      (by simp only [hcoef0, zero_smul])]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [max_eq_left (hcoef v (Finset.mem_of_mem_erase hv))]
  have hlt : (τ.erase v0).card < n := by
    rw [Finset.card_erase_of_mem hv0.1, ← hcard]
    exact Nat.sub_lt (Finset.card_pos.2 ⟨v0, hv0.1⟩) one_pos
  have hproj : projRat (y + t • (d • (vertical : Fin (m + 1) → ℚ))) = z := by
    rw [_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.projection_add, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.projection_smul, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.projection_smul, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.projection_vertical,
      smul_zero, smul_zero, add_zero, hyz]
  obtain ⟨c', hc', hle⟩ := ih _ hlt (τ.erase v0) (S.subset_mem τ hτ _ (Finset.erase_subset _ _)) rfl _ hmem' hproj
  refine ⟨c', hc', le_trans ?_ hle⟩
  have hy'τ : y + t • (d • (vertical : Fin (m + 1) → ℚ)) ∈ rationalCone τ :=
    _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.cone_mono (Finset.erase_subset _ _) hmem'
  rw [heightShiftedFunction_eq_on_cone hℓ hy, heightShiftedFunction_eq_on_cone hℓ hy'τ, map_add, map_smul, map_smul,
    _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.height_add, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.height_smul, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.height_smul, _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.height_vertical]
  simp only [smul_eq_mul]
  have key : t * (d * ℓ vertical) - a * (t * (d * 1)) = t * (d * d) := by rw [hd_def]; ring
  have hnn : 0 ≤ t * (d * d) := mul_nonneg ht0 (mul_self_nonneg d)
  linarith

theorem exists_mem_upperBoundary_of_mem_support (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hw : ¬ IsWallValue S F a)
    {x₀ : Fin (m + 1) → ℚ} (hx₀ : x₀ ∈ S.support) : ∃ x ∈ fiberMaxLocus S F a, projRat x = projRat x₀ := by
  obtain ⟨K, hK⟩ : ∃ K : Finset (Finset (Fin (m + 1) → ℤ)), K = S.cones.filter
      (fun κ => ProjectionIndependent κ ∧ ∃ c ∈ rationalCone κ, projRat c = projRat x₀) := ⟨_, rfl⟩
  have hKmem : ∀ κ, κ ∈ K ↔ κ ∈ S.cones ∧ ProjectionIndependent κ ∧ ∃ c ∈ rationalCone κ, projRat c = projRat x₀ := by
    intro κ; rw [hK, Finset.mem_filter]
  have hpt : ∀ κ ∈ K, ∃ c ∈ rationalCone κ, projRat c = projRat x₀ := fun κ hκ => ((hKmem κ).1 hκ).2.2
  choose! pt hpt_mem hpt_proj using hpt
  have huniq : ∀ κ : Finset (Fin (m + 1) → ℤ), ProjectionIndependent κ → ∀ u ∈ rationalCone κ, ∀ u' ∈ rationalCone κ,
      projRat u = projRat u' → u = u' := by
    intro κ hκ u hu u' hu' he
    obtain ⟨c1, -, rfl⟩ := _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_cone.1 hu
    obtain ⟨c2, -, rfl⟩ := _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_cone.1 hu'
    exact _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.sum_eq_of_projection_eq hκ c1 c2 he
  obtain ⟨τ₀, hτ₀, hx₀τ₀⟩ := _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_support.1 hx₀
  obtain ⟨c₀, ⟨-, hc₀z, κ₀, hκ₀, hκ₀i, hc₀κ⟩, -⟩ :=
    exists_independent_cone_above hc hF hw (projRat x₀) _ τ₀ hτ₀ rfl x₀ hx₀τ₀ rfl
  obtain ⟨κs, hκs, hmax⟩ := K.exists_max_image (fun κ => heightShiftedFunction F a (pt κ))
    ⟨κ₀, (hKmem κ₀).2 ⟨hκ₀, hκ₀i, c₀, hc₀κ, hc₀z⟩⟩
  refine ⟨pt κs, mem_upperBoundary.2 ⟨?_, ?_⟩, hpt_proj κs hκs⟩
  · exact _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_support.2 ⟨κs, ((hKmem κs).1 hκs).1, hpt_mem κs hκs⟩
  · intro y hy hyz
    rw [hpt_proj κs hκs] at hyz
    obtain ⟨τ, hτ, hyτ⟩ := _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.mem_support.1 hy
    obtain ⟨c, ⟨-, hcz, κ, hκ, hκi, hcκ⟩, hle⟩ :=
      exists_independent_cone_above hc hF hw (projRat x₀) _ τ hτ rfl y hyτ hyz
    have hκK : κ ∈ K := (hKmem κ).2 ⟨hκ, hκi, c, hcκ, hcz⟩
    have hceq : c = pt κ := huniq κ hκi c hcκ _ (hpt_mem κ hκK) (by rw [hcz, hpt_proj κ hκK])
    calc heightShiftedFunction F a y ≤ heightShiftedFunction F a c := hle
      _ = heightShiftedFunction F a (pt κ) := by rw [hceq]
      _ ≤ heightShiftedFunction F a (pt κs) := hmax κ hκK

end Desingularization.WeakFactorization.Fans.CobordismSlice
