import Desingularization.WeakFactorization.Fans.Cobordism.AdmissibleCones
import Desingularization.WeakFactorization.Fans.Cobordism.Restriction
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

private theorem image_projRat_subset_of_admissibleFacePair {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}
    {σ₀ P Q : Finset (Fin m → ℤ)} (h : AdmissibleFacePair Δ₀ Δ' σ₀ P Q) :
    projRat '' rationalCone (P.image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) ⊆ rationalCone σ₀ := by
  apply image_projRat_cone_subset_of_forall
  intro u hu
  rcases Finset.mem_union.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    rw [projRat_toRatVec_lowerVertex]
    exact toRatVec_mem_cone' (h.2.1 hv)
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    rw [projRat_toRatVec_upperVertex]
    exact h.2.2.2.1 (toRatVec_mem_cone' hw)

theorem exists_cone_image_projRat_subset {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} {σ : Finset (Fin (m + 1) → ℤ)}
    (hσ : σ ∈ cobordismCones Δ₀ Δ' ψ) : ∃ σ₀ ∈ Δ₀.cones, projRat '' rationalCone σ ⊆ rationalCone σ₀ := by
  obtain ⟨σ₀, P, Q, hadm, rfl⟩ := mem_cobordismCones_iff'.1 hσ
  exact ⟨σ₀, hadm.1, image_projRat_subset_of_admissibleFacePair hadm⟩

theorem mem_verticesOver_of_mem_maximalConesOver {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (hh : CobordismHypotheses Δ₀ Δ' ψ)
    {ρ₀ : Finset (Fin m → ℤ)} (hρ₀ : ρ₀ ∈ Δ₀.cones) {C : Finset (Fin (m + 1) → ℤ)}
    (hC : C ∈ maximalConesOver Δ₀ Δ' ψ ρ₀) : ∀ u ∈ C, u ∈ verticesOver Δ₀ Δ' ψ ρ₀ := by
  intro u hu
  have hCm : C ∈ cobordismCones Δ₀ Δ' ψ ∧ (projRat '' rationalCone C ⊆ rationalCone ρ₀ ∧ C.card = ρ₀.card + 1) := by
    unfold maximalConesOver at hC
    exact Finset.mem_filter.1 hC
  obtain ⟨σ₀, P, Q, hadm, hCeq⟩ := mem_cobordismCones_iff'.1 hCm.1
  have hproj : projRat (toRatVec u) ∈ rationalCone ρ₀ := hCm.2.1 ⟨toRatVec u, toRatVec_mem_cone' hu, rfl⟩
  unfold verticesOver
  rw [hCeq] at hu
  rcases Finset.mem_union.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    rw [projRat_toRatVec_lowerVertex] at hproj
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (mem_of_toRatVec_mem_cone Δ₀ hρ₀ hadm.1 (hadm.2.1 hv) hproj))
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    rw [projRat_toRatVec_upperVertex] at hproj
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨subset_rays_of_mem_cones' hadm.2.2.1 hw, hproj⟩))

theorem linearMap_sum_smul_toRatVec {n : ℕ} (ℓ : (Fin n → ℚ) →ₗ[ℚ] ℚ) (s : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℚ) :
    ℓ (∑ v ∈ s, c v • toRatVec v) = ∑ v ∈ s, c v * ℓ (toRatVec v) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, smul_eq_mul]

theorem mem_cone_inter_of_mem_maximalConesOver {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (hh : CobordismHypotheses Δ₀ Δ' ψ) {D : ℚ}
    (hV : IsConvexHeightBase Δ₀ Δ' ψ D) {ρ₀ : Finset (Fin m → ℤ)} (hρ₀ : ρ₀ ∈ Δ₀.cones)
    {C C' : Finset (Fin (m + 1) → ℤ)} (hC : C ∈ maximalConesOver Δ₀ Δ' ψ ρ₀) (hC' : C' ∈ maximalConesOver Δ₀ Δ' ψ ρ₀)
    {x : Fin (m + 1) → ℚ} (hx : x ∈ rationalCone C) (hx' : x ∈ rationalCone C') : x ∈ rationalCone (C ∩ C') := by
  obtain ⟨ℓ, hℓ⟩ := hV ρ₀ hρ₀ C hC
  obtain ⟨ℓ', hℓ'⟩ := hV ρ₀ hρ₀ C' hC'
  have hCv := mem_verticesOver_of_mem_maximalConesOver hh hρ₀ hC
  have hC'v := mem_verticesOver_of_mem_maximalConesOver hh hρ₀ hC'
  rw [mem_cone_iff'] at hx hx' ⊢
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hxb⟩ := hx'
  have e1 : ℓ x = ∑ u ∈ C, a u * lexHeight Δ₀ D u := by
    rw [hxa, linearMap_sum_smul_toRatVec]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(hℓ u (hCv u hu)).2.2 hu]
  have e2 : ℓ' x = ∑ u ∈ C', b u * lexHeight Δ₀ D u := by
    rw [hxb, linearMap_sum_smul_toRatVec]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(hℓ' u (hC'v u hu)).2.2 hu]
  have i2 : ∑ u ∈ C, a u * lexHeight Δ₀ D u ≤ ℓ' x := by
    rw [hxa, linearMap_sum_smul_toRatVec]
    exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hℓ' u (hCv u hu)).1 (ha u)
  have eb : ∑ u ∈ C', b u * ℓ (toRatVec u) = ℓ x := by
    rw [hxb, linearMap_sum_smul_toRatVec]
  have i1 : ∑ u ∈ C', b u * lexHeight Δ₀ D u ≤ ℓ x := by
    rw [← eb]
    exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hℓ u (hC'v u hu)).1 (hb u)
  have hsum : ∑ u ∈ C', b u * (ℓ (toRatVec u) - lexHeight Δ₀ D u) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hnn : ∀ u ∈ C', 0 ≤ b u * (ℓ (toRatVec u) - lexHeight Δ₀ D u) := fun u hu =>
    mul_nonneg (hb u) (sub_nonneg.2 (hℓ u (hC'v u hu)).1)
  refine ⟨b, hb, ?_⟩
  rw [hxb]
  refine (Finset.sum_subset Finset.inter_subset_right fun u hu hnot => ?_).symm
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum u hu
  rcases mul_eq_zero.1 h0 with h0 | h0
  · rw [h0, zero_smul]
  · exact absurd (Finset.mem_inter.2 ⟨(hℓ u (hC'v u hu)).2.1 (sub_eq_zero.1 h0).symm, hu⟩) hnot

theorem mem_cone_inter_of_linearIndependent {n : ℕ} {C s t : Finset (Fin n → ℤ)}
    (hi : LinearIndependent ℚ (fun v : (C : Set (Fin n → ℤ)) => toRatVec (v : Fin n → ℤ)))
    (hs : s ⊆ C) (ht : t ⊆ C) {x : Fin n → ℚ} (hxs : x ∈ rationalCone s) (hxt : x ∈ rationalCone t) : x ∈ rationalCone (s ∩ t) := by
  rw [mem_cone_iff'] at hxs hxt ⊢
  obtain ⟨a, ha, rfl⟩ := hxs
  obtain ⟨b, hb, hab⟩ := hxt
  have hsum : ∑ v ∈ C, (if v ∈ s then a v else 0) • toRatVec v
      = ∑ v ∈ C, (if v ∈ t then b v else 0) • toRatVec v := by
    rw [← sum_smul_toRatVec_eq_sum_ite hs, ← sum_smul_toRatVec_eq_sum_ite ht]
    exact hab
  have hcoef := coeffs_eq_of_linearIndependent' hi hsum
  refine ⟨a, ha, (Finset.sum_subset Finset.inter_subset_left fun v hvs hvn => ?_).symm⟩
  have hvt : v ∉ t := fun h => hvn (Finset.mem_inter.2 ⟨hvs, h⟩)
  have h1 := hcoef v (hs hvs)
  simp only [hvs, hvt, if_true, if_false] at h1
  rw [h1, zero_smul]

private theorem projRat_toRatVec_not_mem_zero {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ}
    {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ cobordismCones Δ₀ Δ' ψ) {u : Fin (m + 1) → ℤ} (hu : u ∈ σ) :
    projRat (toRatVec u) ∉ ({0} : Set (Fin m → ℚ)) := by
  obtain ⟨σ₀, P, Q, hadm, rfl⟩ := mem_cobordismCones_iff'.1 hσ
  rw [Set.mem_singleton_iff]
  rcases Finset.mem_union.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    rw [projRat_toRatVec_lowerVertex]
    exact (linearIndependent_of_mem_cones' Δ₀ hadm.1).ne_zero ⟨v, hadm.2.1 hv⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
    rw [projRat_toRatVec_upperVertex]
    exact (linearIndependent_of_mem_cones' Δ' hadm.2.2.1).ne_zero ⟨w, hw⟩

theorem cobordismConesMeetInFaces_of (hV : ExistsConvexHeightBase) (hi : CobordismConesLinearIndependent) (hem : ExtendsToMaximalCone) : CobordismConesMeetInFaces := by
  intro m Δ₀ Δ' ψ hyp σ hσ τ hτ
  apply Set.Subset.antisymm
  · rintro x ⟨hxσ, hxτ⟩
    obtain ⟨σ₀, hσ₀, hσsub⟩ := exists_cone_image_projRat_subset hσ
    obtain ⟨τ₀, hτ₀, hτsub⟩ := exists_cone_image_projRat_subset hτ
    have hρ₀ : σ₀ ∩ τ₀ ∈ Δ₀.cones := Δ₀.face_mem σ₀ hσ₀ _ Finset.inter_subset_left
    have hyρ : projRat x ∈ rationalCone (σ₀ ∩ τ₀) := by
      rw [← Δ₀.cone_inter σ₀ hσ₀ τ₀ hτ₀]
      exact ⟨hσsub ⟨x, hxσ, rfl⟩, hτsub ⟨x, hxτ, rfl⟩⟩
    obtain ⟨σ', hσ'σ, hσ'm, hσ'sub, hxσ'⟩ := restrictsOverCones Δ₀ Δ' ψ hyp σ hσ _ hρ₀ x hxσ hyρ
    obtain ⟨τ', hτ'τ, hτ'm, hτ'sub, hxτ'⟩ := restrictsOverCones Δ₀ Δ' ψ hyp τ hτ _ hρ₀ x hxτ hyρ
    rcases (σ₀ ∩ τ₀).eq_empty_or_nonempty with hemp | hne
    · have hσ'e : σ' = ∅ := by
        by_contra hne'
        obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hne'
        have h1 : projRat (toRatVec u) ∈ rationalCone (σ₀ ∩ τ₀) := hσ'sub ⟨_, toRatVec_mem_cone' hu, rfl⟩
        rw [hemp, cone_empty'] at h1
        exact projRat_toRatVec_not_mem_zero hσ (hσ'σ hu) h1
      rw [hσ'e] at hxσ'
      exact cone_mono' (Finset.empty_subset _) hxσ'
    · obtain ⟨P, Q, hPQ, hσ'eq⟩ := conesOverAreAdmissible Δ₀ Δ' ψ hyp σ' hσ'm _ hρ₀ hσ'sub
      obtain ⟨C, hC, hσ'C⟩ := hem Δ₀ Δ' ψ hyp _ P Q hPQ hne
      obtain ⟨P', Q', hPQ', hτ'eq⟩ := conesOverAreAdmissible Δ₀ Δ' ψ hyp τ' hτ'm _ hρ₀ hτ'sub
      obtain ⟨C', hC', hτ'C'⟩ := hem Δ₀ Δ' ψ hyp _ P' Q' hPQ' hne
      rw [← hσ'eq] at hσ'C
      rw [← hτ'eq] at hτ'C'
      obtain ⟨D, hD⟩ := hV Δ₀ Δ' ψ hyp
      have hx1 := mem_cone_inter_of_mem_maximalConesOver hyp hD hρ₀ hC hC'
        (cone_mono' hσ'C hxσ') (cone_mono' hτ'C' hxτ')
      have hCm : C ∈ cobordismCones Δ₀ Δ' ψ := by
        unfold maximalConesOver at hC
        exact (Finset.mem_filter.1 hC).1
      have hC'm : C' ∈ cobordismCones Δ₀ Δ' ψ := by
        unfold maximalConesOver at hC'
        exact (Finset.mem_filter.1 hC').1
      have hx2 := mem_cone_inter_of_linearIndependent (hi Δ₀ Δ' ψ hyp C hCm) hσ'C
        Finset.inter_subset_left hxσ' hx1
      have hx3 := mem_cone_inter_of_linearIndependent (hi Δ₀ Δ' ψ hyp C' hC'm) hτ'C'
        (fun u hu => (Finset.mem_inter.1 (Finset.mem_inter.1 hu).2).2) hxτ' hx2
      refine cone_mono' ?_ hx3
      intro u hu
      simp only [Finset.mem_inter] at hu ⊢
      exact ⟨hσ'σ hu.2.1, hτ'τ hu.1⟩
  · intro x hx
    exact ⟨cone_mono' Finset.inter_subset_left hx, cone_mono' Finset.inter_subset_right hx⟩

end Desingularization.WeakFactorization.Fans.Cobordism
