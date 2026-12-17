import Desingularization.WeakFactorization.Fans.IsIsolatedWall.UnionCones
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.IsIsolatedWall
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans Desingularization.WeakFactorization.WallGeometry

variable {m : ℕ} {Δ₀ Δ Δ' : RegularFan m} {S : SimplicialFan (m + 1)} {F : (Fin (m + 1) → ℚ) → ℚ}
  {σ : Finset (Fin (m + 1) → ℤ)} {β : (Fin (m + 1) → ℤ) → ℚ} {a b c : ℚ}

variable (hW : IsIsolatedWall Δ₀ Δ Δ' S F σ β a b c)
include hW

private theorem cone_subset_of_subset {θ τ : Finset (Fin (m + 1) → ℤ)} (hθ : θ ∈ S.cones) (h : τ ⊆ θ) :
    rationalCone τ ⊆ rationalCone θ := by
  intro x hx
  have hτ : τ ∈ S.cones := S.subset_mem θ hθ τ h
  have he := S.cone_inter θ hθ τ hτ
  rw [Finset.inter_eq_right.mpr h] at he
  rw [← he] at hx
  exact hx.1

private theorem eq_add_vertical_of_projRat_eq {y z : Fin (m + 1) → ℚ} (h : projRat y = projRat z) :
    y = z + (heightCoord y - heightCoord z) • vertical := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [heightCoord, vertical]
  · have hj := congrFun h j
    simp only [projRat] at hj
    simp [vertical, Fin.castSucc_ne_last, hj]

private theorem projRat_add_smul_vertical (z : Fin (m + 1) → ℚ) (s : ℚ) :
    projRat (z + s • vertical) = projRat z := by
  funext j
  simp [projRat, vertical, Fin.castSucc_ne_last]

private theorem heightCoord_add_smul_vertical (z : Fin (m + 1) → ℚ) (s : ℚ) :
    heightCoord (z + s • vertical) = heightCoord z + s := by
  simp [heightCoord, vertical]

private theorem false_of_coeff {ζ τ κ : Finset (Fin (m + 1) → ℤ)} {γ : (Fin (m + 1) → ℤ) → ℚ}
    (hind : LinearIndependent ℚ (fun v : ((ζ : Set (Fin (m + 1) → ℤ))) => toRatVec (v : Fin (m + 1) → ℤ)))
    (hτζ : τ ⊆ ζ) {u : Fin (m + 1) → ℤ} (huζ : u ∈ ζ) (huτ : u ∉ τ) (huκ : u ∈ κ) (hκζ : κ ⊆ ζ)
    {z : Fin (m + 1) → ℚ} (hz : z ∈ rationalCone τ) {s : ℚ} (hneg : s * γ u < 0)
    (hz' : z + s • (∑ w ∈ κ, γ w • toRatVec w) ∈ rationalCone ζ) : False := by
  obtain ⟨e, he0, rfl⟩ := hz
  obtain ⟨e', he'0, he'⟩ := hz'
  let g : (Fin (m + 1) → ℤ) → ℚ := fun w =>
    (if w ∈ τ then e w else 0) + s * (if w ∈ κ then γ w else 0) - e' w
  have hsum : ∑ w ∈ ζ, g w • toRatVec w = 0 := by
    simp only [g, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
      ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτζ, Finset.inter_eq_right.mpr hκζ]
    rw [sub_eq_zero]
    exact he'
  have key := Fintype.linearIndependent_iff.mp hind (fun w => g w)
    (by rw [Finset.sum_finset_coe (fun w => g w • toRatVec w) ζ]; exact hsum) ⟨u, huζ⟩
  simp only [g, huτ, huκ, if_false, if_true] at key
  have := he'0 u
  linarith

private theorem mem_fiberMax_upper_of_face {θ τ : Finset (Fin (m + 1) → ℤ)} (hθ : θ ∈ S.cones) (hσθ : σ ⊆ θ)
    (hτθ : τ ⊆ θ) {u : Fin (m + 1) → ℤ} (huσ : u ∈ σ) (hu : 0 < β u) (huτ : u ∉ τ)
    {z : Fin (m + 1) → ℚ} (hz : z ∈ rationalCone τ) : z ∈ fiberMaxLocus S F b := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀v⟩ := hW.exists_linear_slope_eq
  have hτ : τ ∈ S.cones := S.subset_mem θ hθ τ hτθ
  have hzθ : z ∈ rationalCone θ := cone_subset_of_subset hW hθ hτθ hz
  have hzS : z ∈ S.support := hW.mem_support_of_mem_cone hθ hzθ
  have hcb := hW.wall_lt_upper
  have hac := hW.lower_lt_wall
  unfold fiberMaxLocus
  refine ⟨hzS, fun y hy hyz => ?_⟩
  have htan := apply_le_tangent hW.cobordism hW.projective hθ hσθ hW.vertical_eq_sum hℓ₀ hzθ hy hyz
  rw [hℓ₀v] at htan
  rcases le_or_gt (heightCoord z) (heightCoord y) with hle | hlt
  · nlinarith
  · set δ := heightCoord z - heightCoord y with hδdef
    have hδ : 0 < δ := by linarith
    have hyeq : y = z + (-δ) • vertical := by
      rw [eq_add_vertical_of_projRat_eq hW hyz]; congr 2; ring
    obtain ⟨σ₀, hσ₀, hover⟩ := hW.projective.lies_over θ hθ
    have hconv := hW.projective.convex_support_over σ₀ hσ₀
    have hzP : projRat z ∈ rationalCone σ₀ := hover (Set.mem_image_of_mem _ hzθ)
    have hzin : z ∈ S.support ∩ projRat ⁻¹' rationalCone σ₀ := ⟨hzS, hzP⟩
    have hyin : y ∈ S.support ∩ projRat ⁻¹' rationalCone σ₀ := ⟨hy, by simp only [Set.mem_preimage, hyz]; exact hzP⟩
    have hseg : ∀ s : ℚ, 0 ≤ s → s ≤ δ → z + s • (-vertical) ∈ S.support := by
      intro s hs0 hsδ
      have hc := hconv hzin hyin (a := 1 - s / δ) (b := s / δ)
        (by rw [sub_nonneg, div_le_one hδ]; exact hsδ) (div_nonneg hs0 hδ.le) (by ring)
      have heq : (1 - s / δ) • z + (s / δ) • y = z + s • (-vertical) := by
        rw [hyeq]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        field_simp
        ring
      rw [heq] at hc
      exact hc.1
    obtain ⟨ζ, hζ, s', hs'0, hs'δ, hzζ, hz'ζ⟩ := exists_cone_containing_segment hδ hseg
    have hz'ζ' : z + (-s') • vertical ∈ rationalCone ζ := by rwa [smul_neg, ← neg_smul] at hz'ζ
    obtain ⟨ℓ, hℓ⟩ := hW.projective.linear_on_cones ζ hζ
    have hFz : F z = ℓ z := hℓ z hzζ
    have hFz' : F (z + (-s') • vertical) = ℓ z - s' * ℓ vertical := by
      rw [hℓ _ hz'ζ', map_add, map_smul, smul_eq_mul]; ring
    have hy'S : z + (-s') • vertical ∈ S.support := hW.mem_support_of_mem_cone hζ hz'ζ'
    have hproj' : projRat (z + (-s') • vertical) = projRat z := projRat_add_smul_vertical hW z (-s')
    have hh' : heightCoord (z + (-s') • vertical) = heightCoord z + -s' := heightCoord_add_smul_vertical hW z (-s')
    have htan2 := apply_le_tangent hW.cobordism hW.projective hθ hσθ hW.vertical_eq_sum hℓ₀ hzθ hy'S hproj'
    rw [hh', hℓ₀v, hFz', hFz] at htan2
    have hdc : c ≤ ℓ vertical := by nlinarith
    have hdb : b < ℓ vertical := by
      by_contra hcon
      rw [not_lt] at hcon
      have hσζ : σ ⊆ ζ := hW.subset_of_segment hζ (s := -s') (by linarith) hzζ hz'ζ' hℓ (by linarith) hcon
      have hint := S.cone_inter ζ hζ τ hτ
      have hzi : z ∈ rationalCone (ζ ∩ τ) := by rw [← hint]; exact ⟨hzζ, hz⟩
      rw [hW.vertical_eq_sum] at hz'ζ'
      exact false_of_coeff hW (S.linearIndependent ζ hζ) Finset.inter_subset_left (hσζ huσ)
        (fun h => huτ (Finset.mem_inter.mp h).2) huσ hσζ hzi (by nlinarith) hz'ζ'
    have hnotind : ¬ ProjectionIndependent ζ := not_independent_of_segment (s := -s') (by linarith) hzζ hz'ζ'
    obtain ⟨e, he⟩ := CobordismSlice.vertical_mem_span hζ hnotind
    have htan3 := apply_le_tangent hW.cobordism hW.projective hζ (subset_refl ζ) he hℓ hz'ζ' hy
      (by rw [hyz, hproj'])
    rw [hFz', hh'] at htan3
    rw [hFz]
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hdb)]

private theorem mem_fiberMax_lower_of_face {θ τ : Finset (Fin (m + 1) → ℤ)} (hθ : θ ∈ S.cones) (hσθ : σ ⊆ θ)
    (hτθ : τ ⊆ θ) {u : Fin (m + 1) → ℤ} (huσ : u ∈ σ) (hu : β u < 0) (huτ : u ∉ τ)
    {z : Fin (m + 1) → ℚ} (hz : z ∈ rationalCone τ) : z ∈ fiberMaxLocus S F a := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀v⟩ := hW.exists_linear_slope_eq
  have hτ : τ ∈ S.cones := S.subset_mem θ hθ τ hτθ
  have hzθ : z ∈ rationalCone θ := cone_subset_of_subset hW hθ hτθ hz
  have hzS : z ∈ S.support := hW.mem_support_of_mem_cone hθ hzθ
  have hcb := hW.wall_lt_upper
  have hac := hW.lower_lt_wall
  unfold fiberMaxLocus
  refine ⟨hzS, fun y hy hyz => ?_⟩
  have htan := apply_le_tangent hW.cobordism hW.projective hθ hσθ hW.vertical_eq_sum hℓ₀ hzθ hy hyz
  rw [hℓ₀v] at htan
  rcases le_or_gt (heightCoord y) (heightCoord z) with hle | hlt
  · nlinarith
  · set δ := heightCoord y - heightCoord z with hδdef
    have hδ : 0 < δ := by linarith
    have hyeq : y = z + δ • vertical := eq_add_vertical_of_projRat_eq hW hyz
    obtain ⟨σ₀, hσ₀, hover⟩ := hW.projective.lies_over θ hθ
    have hconv := hW.projective.convex_support_over σ₀ hσ₀
    have hzP : projRat z ∈ rationalCone σ₀ := hover (Set.mem_image_of_mem _ hzθ)
    have hzin : z ∈ S.support ∩ projRat ⁻¹' rationalCone σ₀ := ⟨hzS, hzP⟩
    have hyin : y ∈ S.support ∩ projRat ⁻¹' rationalCone σ₀ := ⟨hy, by simp only [Set.mem_preimage, hyz]; exact hzP⟩
    have hseg : ∀ s : ℚ, 0 ≤ s → s ≤ δ → z + s • vertical ∈ S.support := by
      intro s hs0 hsδ
      have hc := hconv hzin hyin (a := 1 - s / δ) (b := s / δ)
        (by rw [sub_nonneg, div_le_one hδ]; exact hsδ) (div_nonneg hs0 hδ.le) (by ring)
      have heq : (1 - s / δ) • z + (s / δ) • y = z + s • vertical := by
        rw [hyeq]
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [heq] at hc
      exact hc.1
    obtain ⟨ζ, hζ, s', hs'0, hs'δ, hzζ, hz'ζ⟩ := exists_cone_containing_segment hδ hseg
    obtain ⟨ℓ, hℓ⟩ := hW.projective.linear_on_cones ζ hζ
    have hFz : F z = ℓ z := hℓ z hzζ
    have hFz' : F (z + s' • vertical) = ℓ z + s' * ℓ vertical := by
      rw [hℓ _ hz'ζ, map_add, map_smul, smul_eq_mul]
    have hy'S : z + s' • vertical ∈ S.support := hW.mem_support_of_mem_cone hζ hz'ζ
    have hproj' : projRat (z + s' • vertical) = projRat z := projRat_add_smul_vertical hW z s'
    have hh' : heightCoord (z + s' • vertical) = heightCoord z + s' := heightCoord_add_smul_vertical hW z s'
    have htan2 := apply_le_tangent hW.cobordism hW.projective hθ hσθ hW.vertical_eq_sum hℓ₀ hzθ hy'S hproj'
    rw [hh', hℓ₀v, hFz', hFz] at htan2
    have hdc : ℓ vertical ≤ c := by nlinarith
    have hda : ℓ vertical < a := by
      by_contra hcon
      rw [not_lt] at hcon
      have hσζ : σ ⊆ ζ := hW.subset_of_segment hζ (s := s') (by linarith) hzζ hz'ζ hℓ hcon (by linarith)
      have hint := S.cone_inter ζ hζ τ hτ
      have hzi : z ∈ rationalCone (ζ ∩ τ) := by rw [← hint]; exact ⟨hzζ, hz⟩
      rw [hW.vertical_eq_sum] at hz'ζ
      exact false_of_coeff hW (S.linearIndependent ζ hζ) Finset.inter_subset_left (hσζ huσ)
        (fun h => huτ (Finset.mem_inter.mp h).2) huσ hσζ hzi (by nlinarith) hz'ζ
    have hnotind : ¬ ProjectionIndependent ζ := not_independent_of_segment (s := s') (by linarith) hzζ hz'ζ
    obtain ⟨e, he⟩ := CobordismSlice.vertical_mem_span hζ hnotind
    have htan3 := apply_le_tangent hW.cobordism hW.projective hζ (subset_refl ζ) he hℓ hz'ζ hy
      (by rw [hyz, hproj'])
    rw [hFz', hh'] at htan3
    rw [hFz]
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hda)]

theorem isUpperCone_upper_flip {ρ : Finset (Fin (m + 1) → ℤ)} (hη : IsUpperCone S F a (ρ ∪ σ.filter (fun u => 0 < β u)))
    (hn : ¬ σ.filter (fun u => 0 < β u) ⊆ ρ) : IsUpperCone S F b (ρ ∪ σ.filter (fun u => β u < 0)) := by
  have hac := hW.lower_lt_wall
  have hcb := hW.wall_lt_upper
  have hθ : ρ ∪ σ ∈ S.cones := by
    have h := hW.union_mem_cones (K := σ.filter (fun u => 0 < β u)) (dir := -1) hη (Finset.filter_subset _ _)
      Finset.subset_union_right (Or.inr rfl)
      (fun u hu hK => by have := hW.coeff_neg_of_not_mem_posPart hu hK; linarith)
      (fun ℓ s _ h1 h2 => ⟨by linarith, by linarith⟩)
    have heq : ρ ∪ σ.filter (fun u => 0 < β u) ∪ σ = ρ ∪ σ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rwa [heq] at h
  have hsub : ρ ∪ σ.filter (fun u => β u < 0) ⊆ ρ ∪ σ :=
    Finset.union_subset_union (subset_refl ρ) (Finset.filter_subset _ _)
  have hmem : ρ ∪ σ.filter (fun u => β u < 0) ∈ S.cones := S.subset_mem _ hθ _ hsub
  obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.mp hn
  obtain ⟨huσ, hupos⟩ := Finset.mem_filter.mp hu1
  have huτ : u ∉ ρ ∪ σ.filter (fun u => β u < 0) := by
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_lt]
    exact ⟨hu2, fun _ => hupos.le⟩
  have hcone : rationalCone (ρ ∪ σ.filter (fun u => β u < 0)) ⊆ fiberMaxLocus S F b :=
    fun z hz => mem_fiberMax_upper_of_face hW hθ Finset.subset_union_right hsub huσ hupos huτ hz
  exact ⟨hmem, independent_of_cone_subset_upper hW.cobordism hW.projective hW.not_isWall_upper hmem hcone, hcone⟩

theorem isUpperCone_lower_flip {ρ : Finset (Fin (m + 1) → ℤ)} (hη : IsUpperCone S F b (ρ ∪ σ.filter (fun u => β u < 0)))
    (hn : ¬ σ.filter (fun u => β u < 0) ⊆ ρ) : IsUpperCone S F a (ρ ∪ σ.filter (fun u => 0 < β u)) := by
  have hac := hW.lower_lt_wall
  have hcb := hW.wall_lt_upper
  have hθ : ρ ∪ σ ∈ S.cones := by
    have h := hW.union_mem_cones (K := σ.filter (fun u => β u < 0)) (dir := 1) hη (Finset.filter_subset _ _)
      Finset.subset_union_right (Or.inl rfl)
      (fun u hu hK => by have := hW.coeff_pos_of_not_mem_negPart hu hK; linarith)
      (fun ℓ s _ h1 h2 => ⟨by linarith, by linarith⟩)
    have heq : ρ ∪ σ.filter (fun u => β u < 0) ∪ σ = ρ ∪ σ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rwa [heq] at h
  have hsub : ρ ∪ σ.filter (fun u => 0 < β u) ⊆ ρ ∪ σ :=
    Finset.union_subset_union (subset_refl ρ) (Finset.filter_subset _ _)
  have hmem : ρ ∪ σ.filter (fun u => 0 < β u) ∈ S.cones := S.subset_mem _ hθ _ hsub
  obtain ⟨u, hu1, hu2⟩ := Finset.not_subset.mp hn
  obtain ⟨huσ, huneg⟩ := Finset.mem_filter.mp hu1
  have huτ : u ∉ ρ ∪ σ.filter (fun u => 0 < β u) := by
    simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and, not_lt]
    exact ⟨hu2, fun _ => huneg.le⟩
  have hcone : rationalCone (ρ ∪ σ.filter (fun u => 0 < β u)) ⊆ fiberMaxLocus S F a :=
    fun z hz => mem_fiberMax_lower_of_face hW hθ Finset.subset_union_right hsub huσ huneg huτ hz
  exact ⟨hmem, independent_of_cone_subset_upper hW.cobordism hW.projective hW.not_isWall_lower hmem hcone, hcone⟩

end Desingularization.WeakFactorization.Fans.IsIsolatedWall

namespace Desingularization.WeakFactorization.Fans
open Desingularization.WeakFactorization

theorem upper_flip : UpperConesFlip := by
  intro m Δ₀ Δ Δ' S F σ β a b c hW
  exact ⟨fun ρ h1 h2 => hW.isUpperCone_upper_flip h1 h2, fun ρ h1 h2 => hW.isUpperCone_lower_flip h1 h2⟩

theorem _root_.Desingularization.WeakFactorization.Fans.upper_sides : UpperCircuitSides := by
  intro m Δ₀ Δ Δ' S F σ β a b c hW
  exact ⟨hW.isUpperCone_posPart_lower, hW.isUpperCone_negPart_upper,
    fun η h => hW.not_negPart_subset_of_isUpperCone_lower h, fun η h => hW.not_posPart_subset_of_isUpperCone_upper h⟩

theorem _root_.Desingularization.WeakFactorization.Fans.upper_stay : UpperConesStay := by
  intro m Δ₀ Δ Δ' S F σ β a b c hW
  exact ⟨fun η h hn => hW.isUpperCone_upper_of_lower h hn, fun η h hn => hW.isUpperCone_lower_of_upper h hn⟩

end Desingularization.WeakFactorization.Fans
