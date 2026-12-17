import Desingularization.WeakFactorization.Fans.SegmentSupport
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem eq_zero_of_mem_cone_empty {d : ℕ} {x : Fin d → ℚ} (h : x ∈ rationalCone (∅ : Finset (Fin d → ℤ))) : x = 0 := by
  obtain ⟨c, -, rfl⟩ := h
  simp

theorem projRat_sub_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : projRat (x - t • vertical) = projRat x := by
  rw [projRat_sub, projRat_smul, projRat_vertical, smul_zero, sub_zero]

theorem heightCoord_sub_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) : heightCoord (x - t • vertical) = heightCoord x - t := by
  rw [heightCoord_sub, heightCoord_smul, heightCoord_vertical, mul_one]

theorem exists_wall_supporting_slope {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}
    (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {C : Finset (Fin (m + 1) → ℤ)} (hC : C ∈ S.cones)
    {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0) (hx : x ∈ rationalCone C) (hxs : x + s • vertical ∈ rationalCone C) :
    ∃ g, IsWallValue S F g ∧ F (x + s • vertical) = F x + s * g ∧
      ∀ y ∈ S.support, projRat y = projRat x → F y ≤ F x + (heightCoord y - heightCoord x) * g := by
  obtain ⟨σ₀, hσ₀, hCσ₀⟩ := hp.lies_over C hC
  have hpx : projRat x ∈ rationalCone σ₀ := hCσ₀ ⟨x, hx, rfl⟩
  have hσ₀ne : σ₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h1 : projRat x = 0 := eq_zero_of_mem_cone_empty hpx
    have h2 : projRat x = -projRat (x + s • vertical) := by
      rw [projRat_add_smul_vertical, h1, neg_zero]
    obtain ⟨hx0, h3⟩ := hc.eq_zero_of_projRat_eq_neg C hC x hx (x + s • vertical) hxs h2
    have e : heightCoord (x + s • vertical) = heightCoord x + s := heightCoord_add_smul_vertical x s
    rw [h3, hx0] at e
    exact hs (by linarith)
  obtain ⟨σ', hσ', hCσ', hσ'σ₀, hcard⟩ := hp.exists_full_cone_over σ₀ hσ₀ hσ₀ne C hC hCσ₀
  obtain ⟨ℓ, hℓ⟩ := hp.supporting_linear σ₀ hσ₀ σ' hσ' hσ'σ₀ hcard
  have hFeq : ∀ z ∈ rationalCone σ', F z = ℓ z := fun z hz =>
    (hℓ z (mem_support_iff.mpr ⟨σ', hσ', hz⟩) (hσ'σ₀ ⟨z, hz, rfl⟩)).2.2 hz
  have hx' : x ∈ rationalCone σ' := cone_mono hCσ' hx
  have hxs' : x + s • vertical ∈ rationalCone σ' := cone_mono hCσ' hxs
  refine ⟨ℓ vertical, ?_, ?_, ?_⟩
  · obtain ⟨c, hcC, hcirc⟩ :=
      exists_fanCircuit_of_not_projectionIndependent hC (not_projectionIndependent_of_vertical_segment hs hx hxs)
    exact ⟨c, ℓ, hcirc, fun z hz => hFeq z (cone_mono (hcC.trans hCσ') hz), rfl⟩
  · rw [hFeq _ hxs', hFeq _ hx', map_add, map_smul, smul_eq_mul]
  · intro y hy hyx
    have hpy : projRat y ∈ rationalCone σ₀ := hyx ▸ hpx
    rw [hFeq _ hx']
    calc F y ≤ ℓ y := (hℓ y hy hpy).1
      _ = ℓ (x + (heightCoord y - heightCoord x) • vertical) := congrArg ℓ (eq_add_smul_vertical hyx)
      _ = ℓ x + (heightCoord y - heightCoord x) * ℓ vertical := by rw [map_add, map_smul, smul_eq_mul]

theorem exists_wall_slope_below {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}
    (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {x : Fin (m + 1) → ℚ} {t : ℚ} (ht0 : 0 < t)
    (hx : x ∈ S.support) (hy : x - t • vertical ∈ S.support) :
    ∃ g, IsWallValue S F g ∧ (∃ s > 0, x - s • vertical ∈ S.support ∧ F (x - s • vertical) = F x - s * g) ∧
      ∀ y ∈ S.support, projRat y = projRat x → F y ≤ F x + (heightCoord y - heightCoord x) * g := by
  have hseg : ∀ s, 0 < s → s ≤ t → x + s • (-vertical) ∈ S.support := by
    intro s hs0 hst
    rw [smul_neg, ← sub_eq_add_neg]
    refine mem_support_of_between (x := x - t • vertical) (y := x) hc hy hx
      (projRat_sub_smul_vertical x t).symm ?_ ?_ ?_
    · rw [projRat_sub_smul_vertical, projRat_sub_smul_vertical]
    · rw [heightCoord_sub_smul_vertical, heightCoord_sub_smul_vertical]; linarith
    · rw [heightCoord_sub_smul_vertical]; linarith
  obtain ⟨C, hC, hxC, s, hs0, hxsC⟩ := exists_cone_containing_segment_start S ht0 hseg
  have hxsC' : x + (-s) • vertical ∈ rationalCone C := by rwa [neg_smul, ← smul_neg]
  obtain ⟨g, hg, hFs, hsup⟩ := exists_wall_supporting_slope hc hp hC (neg_ne_zero.mpr hs0.ne') hxC hxsC'
  have e : x - s • vertical = x + (-s) • vertical := by rw [neg_smul, sub_eq_add_neg]
  refine ⟨g, hg, ⟨s, hs0, ?_, ?_⟩, hsup⟩
  · rw [e]; exact mem_support_iff.mpr ⟨C, hC, hxsC'⟩
  · rw [e, hFs]; ring

theorem exists_wall_slope_above {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}
    (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {x : Fin (m + 1) → ℚ} {t : ℚ} (ht0 : 0 < t)
    (hx : x ∈ S.support) (hy : x + t • vertical ∈ S.support) :
    ∃ g, IsWallValue S F g ∧ (∃ s > 0, x + s • vertical ∈ S.support ∧ F (x + s • vertical) = F x + s * g) ∧
      ∀ y ∈ S.support, projRat y = projRat x → F y ≤ F x + (heightCoord y - heightCoord x) * g := by
  have hseg : ∀ s, 0 < s → s ≤ t → x + s • vertical ∈ S.support := by
    intro s hs0 hst
    refine mem_support_of_between (x := x) (y := x + t • vertical) hc hx hy
      (projRat_add_smul_vertical x t) (projRat_add_smul_vertical x s) ?_ ?_
    · rw [heightCoord_add_smul_vertical]; linarith
    · rw [heightCoord_add_smul_vertical, heightCoord_add_smul_vertical]; linarith
  obtain ⟨C, hC, hxC, s, hs0, hxsC⟩ := exists_cone_containing_segment_start S ht0 hseg
  obtain ⟨g, hg, hFs, hsup⟩ := exists_wall_supporting_slope hc hp hC hs0.ne' hxC hxsC
  exact ⟨g, hg, ⟨s, hs0, mem_support_iff.mpr ⟨C, hC, hxsC⟩, hFs⟩, hsup⟩

end Desingularization.WeakFactorization.Fans
