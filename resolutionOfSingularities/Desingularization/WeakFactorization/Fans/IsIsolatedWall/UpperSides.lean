import Desingularization.WeakFactorization.WallGeometry.CircuitsOfSegments
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.IsIsolatedWall
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans Desingularization.WeakFactorization.WallGeometry

variable {m : ℕ} {Δ₀ Δ Δ' : RegularFan m} {S : SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ}
  {σ : Finset (Fin (m + 1) → ℤ)} {β : (Fin (m + 1) → ℤ) → ℚ} {a b c : ℚ}

variable (hW : IsIsolatedWall Δ₀ Δ Δ' S F σ β a b c)
include hW

theorem not_isWall_lower : ¬ IsWallValue S F a := by
  exact hW.not_isWall_of_ne a le_rfl (hW.lower_lt_wall.trans hW.wall_lt_upper).le hW.lower_lt_wall.ne

theorem not_isWall_upper : ¬ IsWallValue S F b := by
  exact hW.not_isWall_of_ne b (hW.lower_lt_wall.trans hW.wall_lt_upper).le le_rfl hW.wall_lt_upper.ne'

theorem eq_wall_of_isWall {d : ℚ} (hd : IsWallValue S F d) (ha : a ≤ d) (hb : d ≤ b) : d = c := by
  by_contra h
  exact hW.not_isWall_of_ne d ha hb h hd

theorem subset_of_segment {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones) {x : Fin (m + 1) → ℚ} {s : ℚ} (hs : s ≠ 0)
    (hx : x ∈ rationalCone η) (hxs : x + s • vertical ∈ rationalCone η) {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ : LinearOnCone F η ℓ)
    (ha : a ≤ ℓ vertical) (hb : ℓ vertical ≤ b) : σ ⊆ η := by
  obtain ⟨ℓ₀, hℓ₀, hc⟩ := hW.exists_linear_slope_eq
  have hd : ℓ vertical = c := hW.eq_wall_of_isWall (isWall_of_segment hW.projective hη hs hx hxs hℓ) ha hb
  exact circuit_subset_of_segment hW.projective hW.generic hW.circuit hℓ₀ hη hs hx hxs hℓ (hd.trans hc.symm)

theorem coeff_pos_and_neg_nonempty : (σ.filter (fun u => 0 < β u)).Nonempty ∧ (σ.filter (fun u => β u < 0)).Nonempty := by
  obtain ⟨hσ, -, -⟩ := hW.circuit
  exact Desingularization.WeakFactorization.WallGeometry.coeff_pos_and_neg_nonempty hW.cobordism hσ
    hW.vertical_eq_sum hW.coeff_ne_zero

theorem coeff_pos_of_not_mem_negPart {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) (h : u ∉ σ.filter (fun u => β u < 0)) : 0 < β u := by
  rw [Finset.mem_filter, not_and, not_lt] at h
  exact lt_of_le_of_ne (h hu) (hW.coeff_ne_zero u hu).symm

theorem coeff_neg_of_not_mem_posPart {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) (h : u ∉ σ.filter (fun u => 0 < β u)) : β u < 0 := by
  rw [Finset.mem_filter, not_and, not_lt] at h
  exact lt_of_le_of_ne (h hu) (hW.coeff_ne_zero u hu)

theorem independent_posPart : ProjectionIndependent (σ.filter (fun u => 0 < β u)) := by
  obtain ⟨-, -, hsub⟩ := hW.circuit
  apply hsub
  obtain ⟨u, hu⟩ := hW.coeff_pos_and_neg_nonempty.2
  rw [Finset.mem_filter] at hu
  exact Finset.filter_ssubset.2 ⟨u, hu.1, not_lt.2 hu.2.le⟩

theorem independent_negPart : ProjectionIndependent (σ.filter (fun u => β u < 0)) := by
  obtain ⟨-, -, hsub⟩ := hW.circuit
  apply hsub
  obtain ⟨u, hu⟩ := hW.coeff_pos_and_neg_nonempty.1
  rw [Finset.mem_filter] at hu
  exact Finset.filter_ssubset.2 ⟨u, hu.1, not_lt.2 hu.2.le⟩

theorem mem_support_of_mem_cone {x : Fin (m + 1) → ℚ} {η : Finset (Fin (m + 1) → ℤ)} (hη : η ∈ S.cones) (hx : x ∈ rationalCone η) :
    x ∈ S.support := by
  exact CobordismSlice.mem_support.2 ⟨η, hη, hx⟩

private theorem upperSides_mem_cones : σ ∈ S.cones := by
  obtain ⟨h, -, -⟩ := hW.circuit
  exact h

private theorem upperSides_cone_mono {ζ η : Finset (Fin (m + 1) → ℤ)} (h : ζ ⊆ η) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ rationalCone ζ) : x ∈ rationalCone η := by
  obtain ⟨e, he, rfl⟩ := hx
  refine ⟨fun v => if v ∈ ζ then e v else 0, fun v => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact he v
    · exact le_rfl
  · simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 h]

private theorem upperSides_slope_le_max {t s : ℚ} {θ : Finset (Fin (m + 1) → ℤ)} {x : Fin (m + 1) → ℚ}
    (hx : x ∈ fiberMaxLocus S F t) (hθ : θ ∈ S.cones) (hxθ : x ∈ rationalCone θ)
    (hxs : x + s • vertical ∈ rationalCone θ) {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ : LinearOnCone F θ ℓ) :
    s * ℓ vertical ≤ s * t := by
  simp only [fiberMaxLocus, Set.mem_ofPred_eq] at hx
  have h := hx.2 (x + s • vertical) (hW.mem_support_of_mem_cone hθ hxs) (projection_add_smul_vertical x s)
  rw [height_add_smul_vertical, hℓ _ hxs, hℓ _ hxθ, map_add, map_smul, smul_eq_mul] at h
  have e : t * (heightCoord x + s) = t * heightCoord x + s * t := by ring
  rw [e] at h
  linarith

private theorem upperSides_slope_le_wall {ζ θ : Finset (Fin (m + 1) → ℤ)} (hζ : ζ ⊆ σ) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ rationalCone ζ) (hθ : θ ∈ S.cones) (hxθ : x ∈ rationalCone θ) {s : ℚ}
    (hxs : x + s • vertical ∈ rationalCone θ) {ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ} (hℓ : LinearOnCone F θ ℓ) :
    s * ℓ vertical ≤ s * c := by
  obtain ⟨ℓ₀, hℓ₀, hc⟩ := hW.exists_linear_slope_eq
  have h := apply_le_tangent hW.cobordism hW.projective (upperSides_mem_cones hW) (subset_refl σ)
    hW.vertical_eq_sum hℓ₀ (upperSides_cone_mono hW hζ hx) (hW.mem_support_of_mem_cone hθ hxs)
    (projection_add_smul_vertical x s)
  rw [height_add_smul_vertical, hℓ _ hxs, hℓ _ hxθ, map_add, map_smul, smul_eq_mul, hc] at h
  have e : (heightCoord x + s - heightCoord x) * c = s * c := by ring
  rw [e] at h
  linarith

theorem isUpperCone_posPart_lower : IsUpperCone S F a (σ.filter (fun u => 0 < β u)) := by
  have hσ := upperSides_mem_cones hW
  have hK : σ.filter (fun u => 0 < β u) ⊆ σ := Finset.filter_subset _ _
  unfold IsUpperCone
  refine ⟨S.subset_mem σ hσ _ hK, hW.independent_posPart, ?_⟩
  intro x hx
  by_contra hnot
  obtain ⟨η, hη, s, hs0, hxη, hxsη, hsl⟩ := exists_vertical_segment_of_not_mem_upper hW.cobordism
    hW.projective (hW.mem_support_of_mem_cone hσ (upperSides_cone_mono hW hK hx)) hnot
  obtain ⟨ℓ, hℓ⟩ := hW.projective.linear_on_cones η hη
  have h1 := hsl ℓ hℓ
  have h2 := upperSides_slope_le_wall hW hK hx hη hxη hxsη hℓ
  have hac := hW.lower_lt_wall
  have hcb := hW.wall_lt_upper
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have h3 : ℓ vertical < a := by nlinarith
    have h4 : c ≤ ℓ vertical := by nlinarith
    linarith
  · have h3 : a < ℓ vertical := by nlinarith
    have h4 : ℓ vertical ≤ c := by nlinarith
    have hsub := hW.subset_of_segment hη hs0 hxη hxsη hℓ h3.le (h4.trans hcb.le)
    obtain ⟨u, hu⟩ := hW.coeff_pos_and_neg_nonempty.2
    rw [Finset.mem_filter] at hu
    have hmem := mem_of_mul_coeff_neg (S.linearIndependent η hη) (hK.trans hsub) hsub
      hW.vertical_eq_sum hx hxsη hu.1 (mul_neg_of_pos_of_neg hpos hu.2)
    rw [Finset.mem_filter] at hmem
    linarith [hmem.2, hu.2]

theorem isUpperCone_negPart_upper : IsUpperCone S F b (σ.filter (fun u => β u < 0)) := by
  have hσ := upperSides_mem_cones hW
  have hK : σ.filter (fun u => β u < 0) ⊆ σ := Finset.filter_subset _ _
  unfold IsUpperCone
  refine ⟨S.subset_mem σ hσ _ hK, hW.independent_negPart, ?_⟩
  intro x hx
  by_contra hnot
  obtain ⟨η, hη, s, hs0, hxη, hxsη, hsl⟩ := exists_vertical_segment_of_not_mem_upper hW.cobordism
    hW.projective (hW.mem_support_of_mem_cone hσ (upperSides_cone_mono hW hK hx)) hnot
  obtain ⟨ℓ, hℓ⟩ := hW.projective.linear_on_cones η hη
  have h1 := hsl ℓ hℓ
  have h2 := upperSides_slope_le_wall hW hK hx hη hxη hxsη hℓ
  have hac := hW.lower_lt_wall
  have hcb := hW.wall_lt_upper
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have h3 : ℓ vertical < b := by nlinarith
    have h4 : c ≤ ℓ vertical := by nlinarith
    have hsub := hW.subset_of_segment hη hs0 hxη hxsη hℓ (hac.le.trans h4) h3.le
    obtain ⟨u, hu⟩ := hW.coeff_pos_and_neg_nonempty.1
    rw [Finset.mem_filter] at hu
    have hmem := mem_of_mul_coeff_neg (S.linearIndependent η hη) (hK.trans hsub) hsub
      hW.vertical_eq_sum hx hxsη hu.1 (mul_neg_of_neg_of_pos hneg hu.2)
    rw [Finset.mem_filter] at hmem
    linarith [hmem.2, hu.2]
  · have h3 : b < ℓ vertical := by nlinarith
    have h4 : ℓ vertical ≤ c := by nlinarith
    linarith

theorem not_negPart_subset_of_isUpperCone_lower {η : Finset (Fin (m + 1) → ℤ)} (hη : IsUpperCone S F a η) : ¬ σ.filter (fun u => β u < 0) ⊆ η := by
  intro hsub
  obtain ⟨-, -, hmax⟩ := hη
  obtain ⟨ℓ₀, hℓ₀, hc⟩ := hW.exists_linear_slope_eq
  have hσ := upperSides_mem_cones hW
  have hK : σ.filter (fun u => β u < 0) ⊆ σ := Finset.filter_subset _ _
  have hs := stepBound_pos σ β
  have hx0 := sum_add_smul_vertical_mem_cone hK hW.vertical_eq_sum (s := 0)
    (fun u _ _ => by simp) (fun u _ => by simp)
  rw [zero_smul, add_zero] at hx0
  have hxs := sum_add_smul_vertical_mem_cone hK hW.vertical_eq_sum (s := stepBound σ β)
    (fun u hu huK => mul_nonneg hs.le (hW.coeff_pos_of_not_mem_negPart hu huK).le)
    (fun u hu => one_add_mul_coeff_nonneg (abs_of_pos hs).le (hK hu))
  have hxK : (∑ u ∈ σ.filter (fun u => β u < 0), toRatVec u) ∈ rationalCone (σ.filter (fun u => β u < 0)) := by
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
    simp only [one_smul]
    rfl
  have h := upperSides_slope_le_max hW (hmax (upperSides_cone_mono hW hsub hxK)) hσ hx0 hxs hℓ₀
  rw [hc] at h
  have hac := hW.lower_lt_wall
  nlinarith

theorem not_posPart_subset_of_isUpperCone_upper {η : Finset (Fin (m + 1) → ℤ)} (hη : IsUpperCone S F b η) : ¬ σ.filter (fun u => 0 < β u) ⊆ η := by
  intro hsub
  obtain ⟨-, -, hmax⟩ := hη
  obtain ⟨ℓ₀, hℓ₀, hc⟩ := hW.exists_linear_slope_eq
  have hσ := upperSides_mem_cones hW
  have hK : σ.filter (fun u => 0 < β u) ⊆ σ := Finset.filter_subset _ _
  have hs := stepBound_pos σ β
  have hx0 := sum_add_smul_vertical_mem_cone hK hW.vertical_eq_sum (s := 0)
    (fun u _ _ => by simp) (fun u _ => by simp)
  rw [zero_smul, add_zero] at hx0
  have hxs := sum_add_smul_vertical_mem_cone hK hW.vertical_eq_sum (s := -stepBound σ β)
    (fun u hu huK => by
      have := hW.coeff_neg_of_not_mem_posPart hu huK
      nlinarith)
    (fun u hu => one_add_mul_coeff_nonneg (by rw [abs_neg, abs_of_pos hs]) (hK hu))
  have hxK : (∑ u ∈ σ.filter (fun u => 0 < β u), toRatVec u) ∈ rationalCone (σ.filter (fun u => 0 < β u)) := by
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
    simp only [one_smul]
    rfl
  have h := upperSides_slope_le_max hW (hmax (upperSides_cone_mono hW hsub hxK)) hσ hx0 hxs hℓ₀
  rw [hc] at h
  have hcb := hW.wall_lt_upper
  nlinarith

theorem isUpperCone_upper_of_lower {η : Finset (Fin (m + 1) → ℤ)} (hη : IsUpperCone S F a η) (hn : ¬ σ.filter (fun u => 0 < β u) ⊆ η) :
    IsUpperCone S F b η := by
  obtain ⟨hηc, hind, hmax⟩ := hη
  unfold IsUpperCone
  refine ⟨hηc, hind, ?_⟩
  intro x hx
  by_contra hnot
  obtain ⟨θ, hθ, s, hs0, hxθ, hxsθ, hsl⟩ := exists_vertical_segment_of_not_mem_upper hW.cobordism
    hW.projective (hW.mem_support_of_mem_cone hηc hx) hnot
  obtain ⟨ℓ, hℓ⟩ := hW.projective.linear_on_cones θ hθ
  have h1 := hsl ℓ hℓ
  have h2 := upperSides_slope_le_max hW (hmax hx) hθ hxθ hxsθ hℓ
  have hac := hW.lower_lt_wall
  have hcb := hW.wall_lt_upper
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have h3 : ℓ vertical < b := by nlinarith
    have h4 : a ≤ ℓ vertical := by nlinarith
    have hsub := hW.subset_of_segment hθ hs0 hxθ hxsθ hℓ h4 h3.le
    apply hn
    intro u hu
    have hu' := Finset.mem_filter.1 hu
    have hxi : x ∈ rationalCone (η ∩ θ) := by
      rw [← S.cone_inter η hηc θ hθ]
      exact ⟨hx, hxθ⟩
    have hmem := mem_of_mul_coeff_neg (S.linearIndependent θ hθ) Finset.inter_subset_right hsub
      hW.vertical_eq_sum hxi hxsθ hu'.1 (mul_neg_of_neg_of_pos hneg hu'.2)
    exact Finset.mem_of_mem_inter_left hmem
  · have h3 : b < ℓ vertical := by nlinarith
    have h4 : ℓ vertical ≤ a := by nlinarith
    linarith

theorem isUpperCone_lower_of_upper {η : Finset (Fin (m + 1) → ℤ)} (hη : IsUpperCone S F b η) (hn : ¬ σ.filter (fun u => β u < 0) ⊆ η) :
    IsUpperCone S F a η := by
  obtain ⟨hηc, hind, hmax⟩ := hη
  unfold IsUpperCone
  refine ⟨hηc, hind, ?_⟩
  intro x hx
  by_contra hnot
  obtain ⟨θ, hθ, s, hs0, hxθ, hxsθ, hsl⟩ := exists_vertical_segment_of_not_mem_upper hW.cobordism
    hW.projective (hW.mem_support_of_mem_cone hηc hx) hnot
  obtain ⟨ℓ, hℓ⟩ := hW.projective.linear_on_cones θ hθ
  have h1 := hsl ℓ hℓ
  have h2 := upperSides_slope_le_max hW (hmax hx) hθ hxθ hxsθ hℓ
  have hac := hW.lower_lt_wall
  have hcb := hW.wall_lt_upper
  rcases lt_or_gt_of_ne hs0 with hneg | hpos
  · have h3 : ℓ vertical < a := by nlinarith
    have h4 : b ≤ ℓ vertical := by nlinarith
    linarith
  · have h3 : a < ℓ vertical := by nlinarith
    have h4 : ℓ vertical ≤ b := by nlinarith
    have hsub := hW.subset_of_segment hθ hs0 hxθ hxsθ hℓ h3.le h4
    apply hn
    intro u hu
    have hu' := Finset.mem_filter.1 hu
    have hxi : x ∈ rationalCone (η ∩ θ) := by
      rw [← S.cone_inter η hηc θ hθ]
      exact ⟨hx, hxθ⟩
    have hmem := mem_of_mul_coeff_neg (S.linearIndependent θ hθ) Finset.inter_subset_right hsub
      hW.vertical_eq_sum hxi hxsθ hu'.1 (mul_neg_of_pos_of_neg hpos hu'.2)
    exact Finset.mem_of_mem_inter_left hmem

end Desingularization.WeakFactorization.Fans.IsIsolatedWall

namespace Desingularization.WeakFactorization.WallGeometry
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

theorem upper_sides : UpperCircuitSides := by
  intro m Δ₀ Δ Δ' S F σ β a b c hW
  exact ⟨hW.isUpperCone_posPart_lower, hW.isUpperCone_negPart_upper,
    fun η hη => hW.not_negPart_subset_of_isUpperCone_lower hη,
    fun η hη => hW.not_posPart_subset_of_isUpperCone_upper hη⟩

theorem upper_stay : UpperConesStay := by
  intro m Δ₀ Δ Δ' S F σ β a b c hW
  exact ⟨fun η hη hn => hW.isUpperCone_upper_of_lower hη hn,
    fun η hη hn => hW.isUpperCone_lower_of_upper hη hn⟩

end Desingularization.WeakFactorization.WallGeometry
