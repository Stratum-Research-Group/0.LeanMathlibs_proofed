import Desingularization.WeakFactorization.Fans.WallSlopes
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

variable {m : ℕ}

theorem exists_bound_wall_values {S : SimplicialFan (m + 1)} {Δ₀ : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} (hp : IsProjectiveToricCobordism S Δ₀ F) :
    ∃ M, ∀ g, IsWallValue S F g → |g| ≤ M := by
  classical
  let f : Finset (Fin (m + 1) → ℤ) → ℚ := fun σ =>
    if h : ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, LinearOnCone F σ ℓ then (Classical.choose h) vertical else 0
  refine ⟨∑ σ ∈ S.cones, |f σ|, ?_⟩
  rintro g ⟨σ, ℓ, hσ, hℓ, rfl⟩
  have hex : ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, LinearOnCone F σ ℓ := ⟨ℓ, hℓ⟩
  have hf : f σ = ℓ vertical := by
    simp only [f]
    rw [dif_pos hex]
    exact vertical_slope_unique hσ (Classical.choose_spec hex) hℓ
  rw [← hf]
  exact Finset.single_le_sum (f := fun τ => |f τ|) (fun τ _ => abs_nonneg _) hσ.1

section
variable {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ}

theorem eq_of_projRat_eq_of_heightCoord_eq {x y : Fin (m + 1) → ℚ} (hyx : projRat y = projRat x) (h : heightCoord x = heightCoord y) : y = x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact h.symm
  · exact congrFun hyx j

private theorem sliceEnds_sub_smul_vertical_eq {x y : Fin (m + 1) → ℚ} (hyx : projRat y = projRat x) :
    x - (heightCoord x - heightCoord y) • vertical = y :=
  eq_of_projRat_eq_of_heightCoord_eq (by rw [projRat_sub_smul_vertical, hyx])
    (by rw [heightCoord_sub_smul_vertical]; ring)

theorem mem_fiberMaxLocus_iff_lowest (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {M : ℚ} (hM : ∀ g, IsWallValue S F g → |g| ≤ M)
    {a : ℚ} (ha : M < a) {x : Fin (m + 1) → ℚ} :
    x ∈ fiberMaxLocus S F a ↔ x ∈ S.support ∧ ∀ y ∈ S.support, projRat y = projRat x → heightCoord x ≤ heightCoord y := by
  have hMa : ∀ g, IsWallValue S F g → g < a := fun g hg => lt_of_le_of_lt ((le_abs_self g).trans (hM g hg)) ha
  simp only [fiberMaxLocus, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun y hy hyx => ?_⟩
    by_contra hlt
    push Not at hlt
    have hy' : x - (heightCoord x - heightCoord y) • vertical ∈ S.support := by
      rw [sliceEnds_sub_smul_vertical_eq hyx]; exact hy
    obtain ⟨g, hg, ⟨s, hs, hsS, hFs⟩, -⟩ := exists_wall_slope_below hc hp (sub_pos.mpr hlt) hx hy'
    have h1 := hmax _ hsS (projRat_sub_smul_vertical x s)
    rw [hFs, heightCoord_sub_smul_vertical] at h1
    have h2 := hMa g hg
    nlinarith [mul_pos hs (sub_pos.mpr h2)]
  · rintro ⟨hx, hlow⟩
    refine ⟨hx, fun y hy hyx => ?_⟩
    rcases (hlow y hy hyx).lt_or_eq with hlt | heq
    · have hy' : x + (heightCoord y - heightCoord x) • vertical ∈ S.support := by
        rw [← eq_add_smul_vertical hyx]; exact hy
      obtain ⟨g, hg, -, hsup⟩ := exists_wall_slope_above hc hp (sub_pos.mpr hlt) hx hy'
      have h1 := hsup y hy hyx
      have h2 := hMa g hg
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h2)]
    · rw [eq_of_projRat_eq_of_heightCoord_eq hyx heq]

theorem mem_fiberMaxLocus_neg_iff_highest (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {M : ℚ} (hM : ∀ g, IsWallValue S F g → |g| ≤ M)
    {a : ℚ} (ha : M < a) {x : Fin (m + 1) → ℚ} :
    x ∈ fiberMaxLocus S F (-a) ↔ x ∈ S.support ∧ ∀ y ∈ S.support, projRat y = projRat x → heightCoord y ≤ heightCoord x := by
  have hMa : ∀ g, IsWallValue S F g → -a < g := fun g hg => by
    have := hM g hg
    have := neg_abs_le g
    linarith
  simp only [fiberMaxLocus, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, fun y hy hyx => ?_⟩
    by_contra hlt
    push Not at hlt
    have hy' : x + (heightCoord y - heightCoord x) • vertical ∈ S.support := by
      rw [← eq_add_smul_vertical hyx]; exact hy
    obtain ⟨g, hg, ⟨s, hs, hsS, hFs⟩, -⟩ := exists_wall_slope_above hc hp (sub_pos.mpr hlt) hx hy'
    have h1 := hmax _ hsS (projRat_add_smul_vertical x s)
    rw [hFs, heightCoord_add_smul_vertical] at h1
    have h2 := hMa g hg
    nlinarith [mul_pos hs (show 0 < g + a by linarith)]
  · rintro ⟨hx, hhigh⟩
    refine ⟨hx, fun y hy hyx => ?_⟩
    rcases (hhigh y hy hyx).lt_or_eq with hlt | heq
    · have hy' : x - (heightCoord x - heightCoord y) • vertical ∈ S.support := by
        rw [sliceEnds_sub_smul_vertical_eq hyx]; exact hy
      obtain ⟨g, hg, -, hsup⟩ := exists_wall_slope_below hc hp (sub_pos.mpr hlt) hx hy'
      have h1 := hsup y hy hyx
      have h2 := hMa g hg
      nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < g + a by linarith)]
    · rw [eq_of_projRat_eq_of_heightCoord_eq hyx heq.symm]

theorem isLowerBoundaryCone_iff (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {M : ℚ} (hM : ∀ g, IsWallValue S F g → |g| ≤ M)
    {a : ℚ} (ha : M < a) {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones) :
    (ProjectionIndependent σ ∧ rationalCone σ ⊆ fiberMaxLocus S F a) ↔ IsLowerBoundaryCone S σ := by
  unfold IsLowerBoundaryCone
  constructor
  · rintro ⟨-, hsub⟩
    refine ⟨hσ, fun x hx => ⟨1, one_pos, fun t ht0 _ hmem => ?_⟩⟩
    have hlow := ((mem_fiberMaxLocus_iff_lowest hc hp hM ha).1 (hsub hx)).2 _ hmem (projRat_sub_smul_vertical x t)
    rw [heightCoord_sub_smul_vertical] at hlow
    linarith
  · intro hL
    refine ⟨hc.lower_projectionIndependent σ hL, fun x hx => ?_⟩
    have hxS : x ∈ S.support := (Desingularization.WeakFactorization.Fans.mem_support_iff).2 ⟨σ, hσ, hx⟩
    rw [mem_fiberMaxLocus_iff_lowest hc hp hM ha]
    refine ⟨hxS, fun y hy hyx => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨-, hL2⟩ := hL
    obtain ⟨ε, hε, hout⟩ := hL2 x hx
    have ht0 : 0 < min (ε / 2) (heightCoord x - heightCoord y) := lt_min (half_pos hε) (sub_pos.mpr hlt)
    have htε : min (ε / 2) (heightCoord x - heightCoord y) < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have htd : min (ε / 2) (heightCoord x - heightCoord y) ≤ heightCoord x - heightCoord y := min_le_right _ _
    apply hout _ ht0 htε
    refine mem_support_of_between hc hy hxS hyx.symm (by rw [projRat_sub_smul_vertical, hyx]) ?_ ?_
    · rw [heightCoord_sub_smul_vertical]; linarith
    · rw [heightCoord_sub_smul_vertical]; linarith

theorem isUpperBoundaryCone_iff (hc : IsToricCobordism S Δ Δ') (hp : IsProjectiveToricCobordism S Δ₀ F) {M : ℚ} (hM : ∀ g, IsWallValue S F g → |g| ≤ M)
    {a : ℚ} (ha : M < a) {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones) :
    (ProjectionIndependent σ ∧ rationalCone σ ⊆ fiberMaxLocus S F (-a)) ↔ IsUpperBoundaryCone S σ := by
  unfold IsUpperBoundaryCone
  constructor
  · rintro ⟨-, hsub⟩
    refine ⟨hσ, fun x hx => ⟨1, one_pos, fun t ht0 _ hmem => ?_⟩⟩
    have hhigh := ((mem_fiberMaxLocus_neg_iff_highest hc hp hM ha).1 (hsub hx)).2 _ hmem (projRat_add_smul_vertical x t)
    rw [heightCoord_add_smul_vertical] at hhigh
    linarith
  · intro hU
    refine ⟨hc.upper_projectionIndependent σ hU, fun x hx => ?_⟩
    have hxS : x ∈ S.support := (Desingularization.WeakFactorization.Fans.mem_support_iff).2 ⟨σ, hσ, hx⟩
    rw [mem_fiberMaxLocus_neg_iff_highest hc hp hM ha]
    refine ⟨hxS, fun y hy hyx => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨-, hU2⟩ := hU
    obtain ⟨ε, hε, hout⟩ := hU2 x hx
    have ht0 : 0 < min (ε / 2) (heightCoord y - heightCoord x) := lt_min (half_pos hε) (sub_pos.mpr hlt)
    have htε : min (ε / 2) (heightCoord y - heightCoord x) < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have htd : min (ε / 2) (heightCoord y - heightCoord x) ≤ heightCoord y - heightCoord x := min_le_right _ _
    apply hout _ ht0 htε
    refine mem_support_of_between hc hxS hy hyx (projRat_add_smul_vertical x _) ?_ ?_
    · rw [heightCoord_add_smul_vertical]; linarith
    · rw [heightCoord_add_smul_vertical]; linarith

end

theorem slice_ends : ExtremeSlicesAreEnds := by
  unfold ExtremeSlicesAreEnds
  intro m Δ₀ Δ Δ' S F hc hp
  obtain ⟨M, hM⟩ := exists_bound_wall_values hp
  refine ⟨M + 1, fun a ha => ⟨?_, ?_⟩⟩
  · rw [← hc.lower_image_eq]
    ext τ
    simp only [sliceCones, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨σ, ⟨h1, h2⟩, h3⟩
      exact ⟨σ, ⟨h1, (isLowerBoundaryCone_iff hc hp hM (by linarith) h1).1 h2⟩, h3⟩
    · rintro ⟨σ, ⟨h1, h2⟩, h3⟩
      exact ⟨σ, ⟨h1, (isLowerBoundaryCone_iff hc hp hM (by linarith) h1).2 h2⟩, h3⟩
  · rw [← hc.upper_image_eq]
    ext τ
    simp only [sliceCones, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨σ, ⟨h1, h2⟩, h3⟩
      exact ⟨σ, ⟨h1, (isUpperBoundaryCone_iff hc hp hM (by linarith) h1).1 h2⟩, h3⟩
    · rintro ⟨σ, ⟨h1, h2⟩, h3⟩
      exact ⟨σ, ⟨h1, (isUpperBoundaryCone_iff hc hp hM (by linarith) h1).2 h2⟩, h3⟩

end Desingularization.WeakFactorization.Fans
