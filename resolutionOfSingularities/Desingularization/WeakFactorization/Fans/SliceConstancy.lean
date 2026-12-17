import Desingularization.WeakFactorization.Fans.WallSlopes
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

private theorem sc_eq_of_projRat_heightCoord {u w : Fin (m + 1) → ℚ} (h1 : projRat u = projRat w)
    (h2 : heightCoord u = heightCoord w) : u = w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h2
  · exact congrFun h1 j

private theorem sc_projRat_add_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) :
    projRat (x + t • vertical) = projRat x := by
  have h := projRat_sub_smul_vertical x (-t)
  simpa [sub_eq_add_neg, neg_smul] using h

private theorem sc_heightCoord_add_smul_vertical (x : Fin (m + 1) → ℚ) (t : ℚ) :
    heightCoord (x + t • vertical) = heightCoord x + t := by
  have h := heightCoord_sub_smul_vertical x (-t)
  simpa [sub_eq_add_neg, neg_smul] using h

theorem fiberMaxLocus_subset_of_no_wall {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}
    (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {a b : ℚ} (hab : a ≤ b)
    (hw : ∀ c, a ≤ c → c ≤ b → ¬ IsWallValue S F c) {x : Fin (m + 1) → ℚ} (hx : x ∈ fiberMaxLocus S F a) :
    x ∈ fiberMaxLocus S F b := by
  simp only [fiberMaxLocus, Set.mem_ofPred_eq] at hx ⊢
  refine ⟨hx.1, fun y hy hproj => ?_⟩
  rcases le_or_gt (heightCoord x) (heightCoord y) with hxy | hxy
  · have h1 := hx.2 y hy hproj
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]
  · have hyeq : x - (heightCoord x - heightCoord y) • vertical = y :=
      sc_eq_of_projRat_heightCoord (by rw [projRat_sub_smul_vertical, hproj])
        (by rw [heightCoord_sub_smul_vertical]; ring)
    obtain ⟨g, hg, ⟨s, hs, hsm, hFs⟩, hle⟩ :=
      exists_wall_slope_below hc hp (sub_pos.mpr hxy) hx.1 (by rw [hyeq]; exact hy)
    have hga : a ≤ g := by
      have h2 := hx.2 _ hsm (projRat_sub_smul_vertical x s)
      rw [hFs, heightCoord_sub_smul_vertical] at h2
      nlinarith
    have hgb : b < g := not_le.mp fun h => hw g hga h hg
    have h3 := hle y hy hproj
    nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hgb)]

theorem fiberMaxLocus_superset_of_no_wall {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}
    (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {a b : ℚ} (hab : a ≤ b)
    (hw : ∀ c, a ≤ c → c ≤ b → ¬ IsWallValue S F c) {x : Fin (m + 1) → ℚ} (hx : x ∈ fiberMaxLocus S F b) :
    x ∈ fiberMaxLocus S F a := by
  simp only [fiberMaxLocus, Set.mem_ofPred_eq] at hx ⊢
  refine ⟨hx.1, fun y hy hproj => ?_⟩
  rcases le_or_gt (heightCoord y) (heightCoord x) with hxy | hxy
  · have h1 := hx.2 y hy hproj
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy)]
  · have hyeq : x + (heightCoord y - heightCoord x) • vertical = y :=
      sc_eq_of_projRat_heightCoord (by rw [sc_projRat_add_smul_vertical, hproj])
        (by rw [sc_heightCoord_add_smul_vertical]; ring)
    obtain ⟨g, hg, ⟨s, hs, hsm, hFs⟩, hle⟩ :=
      exists_wall_slope_above hc hp (sub_pos.mpr hxy) hx.1 (by rw [hyeq]; exact hy)
    have hgb : g ≤ b := by
      have h2 := hx.2 _ hsm (sc_projRat_add_smul_vertical x s)
      rw [hFs, sc_heightCoord_add_smul_vertical] at h2
      nlinarith
    have hga : g < a := not_le.mp fun h => hw g h hgb hg
    have h3 := hle y hy hproj
    nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hga)]

theorem slice_constant_between_walls : SliceConstantBetweenWalls := by
  intro m Δ₀ Δ Δ' S F hc hp a b hab hw
  have h : fiberMaxLocus S F a = fiberMaxLocus S F b :=
    Set.Subset.antisymm (fun x hx => fiberMaxLocus_subset_of_no_wall hc hp hab hw hx)
      (fun x hx => fiberMaxLocus_superset_of_no_wall hc hp hab hw hx)
  unfold sliceCones
  rw [h]

end Desingularization.WeakFactorization.Fans
