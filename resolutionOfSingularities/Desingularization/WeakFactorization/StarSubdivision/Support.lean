import Desingularization.WeakFactorization.StarSubdivision.BasisFrame.BasisFrame
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.WeakFactorization

variable {m : ℕ} {A C : RegularFan m} {τ : Finset (Fin m → ℤ)}

theorem cast_sum_mem_cone_union (ρ : Finset (Fin m → ℤ)) : _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v) ∈ rationalCone (ρ ∪ τ) := by
  rw [StarSubdivision.cast_sum]
  exact sum_mem_cone τ _ (fun v hv => cast_mem_cone_of_mem (Finset.mem_union_right ρ hv))

theorem cone_cases_of_isStar (hS : C.IsStarSubdivision A τ) {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ C.cones) :
    (σ ∈ A.cones ∧ ¬ τ ⊆ σ) ∨
    ∃ ρ ∈ A.cones, ¬ τ ⊆ ρ ∧ ρ ∪ τ ∈ A.cones ∧ σ = insert (∑ v ∈ τ, v) ρ := by
  unfold RegularFan.IsStarSubdivision at hS
  exact (hS.2.2 σ).mp hσ

theorem exists_cone_superset_of_isStar (hS : C.IsStarSubdivision A τ) {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ C.cones) :
    ∃ σ' ∈ A.cones, rationalCone σ ⊆ rationalCone σ' := by
  rcases cone_cases_of_isStar hS hσ with ⟨hA, -⟩ | ⟨ρ, -, -, hρτ, rfl⟩
  · exact ⟨σ, hA, subset_rfl⟩
  · refine ⟨ρ ∪ τ, hρτ, cone_subset_cone_of_forall_mem fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact cast_sum_mem_cone_union ρ
    · exact cast_mem_cone_of_mem (Finset.mem_union_left τ hv)

theorem support_subset_of_isStar (hS : C.IsStarSubdivision A τ) : C.support ⊆ A.support := by
  intro x hx
  unfold RegularFan.support at hx ⊢
  rw [Set.mem_iUnion₂] at hx ⊢
  obtain ⟨σ, hσ, hxσ⟩ := hx
  obtain ⟨σ', hσ', hsub⟩ := exists_cone_superset_of_isStar hS hσ
  exact ⟨σ', hσ', hsub hxσ⟩

theorem exists_star_cone_mem (hS : C.IsStarSubdivision A τ) {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ A.cones) (hτ : τ ⊆ σ)
    {x : Fin m → ℚ} (hx : x ∈ rationalCone σ) :
    ∃ u ∈ τ, insert (∑ v ∈ τ, v) (σ.erase u) ∈ C.cones ∧ x ∈ rationalCone (insert (∑ v ∈ τ, v) (σ.erase u)) := by
  have hS' := hS
  unfold RegularFan.IsStarSubdivision at hS'
  obtain ⟨-, h2, hiff⟩ := hS'
  simp only [cone_eq_setOf_nonneg_combination, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨c, hc0, hx⟩ := hx
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, hu, hmin⟩ := τ.exists_min_image c hτne
  obtain ⟨F⟩ := A.nonempty_frame_of_mem_cones hσ
  have hsσ : (∑ v ∈ τ, v) ∉ σ := sum_not_mem_of_two_le_card F hτ h2
  have hsne : ∀ v ∈ σ.erase u, v ≠ ∑ w ∈ τ, w := fun v hv h => hsσ (h ▸ Finset.mem_of_mem_erase hv)
  refine ⟨u, hu, ?_, ?_⟩
  · rw [hiff]
    right
    refine ⟨σ.erase u, A.2 σ hσ _ (Finset.erase_subset u σ), fun h => by simpa using h hu, ?_, rfl⟩
    have hunion : σ.erase u ∪ τ = σ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨-, hv⟩ | hv)
        exacts [hv, hτ hv]
      · intro hv
        by_cases h : v = u
        · exact Or.inr (h ▸ hu)
        · exact Or.inl ⟨h, hv⟩
    rw [hunion]
    exact hσ
  · refine ⟨fun v => if v = ∑ w ∈ τ, w then c u else if v ∈ τ then c v - c u else c v, ?_, ?_⟩
    · intro v
      dsimp only
      split_ifs with h₁ h₂
      · exact hc0 u
      · exact sub_nonneg.mpr (hmin v h₂)
      · exact hc0 v
    · beta_reduce
      rw [Finset.sum_insert (fun h => hsne _ h rfl), if_pos rfl]
      have e1 : ∑ v ∈ σ.erase u, (if v = ∑ w ∈ τ, w then c u else if v ∈ τ then c v - c u else c v) • Fans.toRatVec v
          = ∑ v ∈ σ, (if v ∈ τ then c v - c u else c v) • Fans.toRatVec v := by
        rw [← Finset.add_sum_erase σ _ (hτ hu)]
        simp only [hu, ↓reduceIte, sub_self, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [if_neg (hsne v hv)]
      have e2 : ∑ v ∈ σ, (if v ∈ τ then c v - c u else c v) • Fans.toRatVec v
          = ∑ v ∈ σ, c v • Fans.toRatVec v - c u • ∑ v ∈ τ, Fans.toRatVec v := by
        have hpt : ∀ v, (if v ∈ τ then c v - c u else c v) • Fans.toRatVec v
            = c v • Fans.toRatVec v - (if v ∈ τ then c u • Fans.toRatVec v else 0) := by
          intro v
          split_ifs <;> simp [sub_smul]
        simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hτ,
          Finset.smul_sum]
      rw [e1, e2, StarSubdivision.cast_sum, hx]
      abel

theorem support_eq_of_isStar (hS : C.IsStarSubdivision A τ) : C.support = A.support := by
  refine (support_subset_of_isStar hS).antisymm fun x hx => ?_
  have hS' := hS
  unfold RegularFan.IsStarSubdivision at hS'
  unfold RegularFan.support at hx ⊢
  rw [Set.mem_iUnion₂] at hx ⊢
  obtain ⟨σ, hσ, hxσ⟩ := hx
  by_cases hτσ : τ ⊆ σ
  · obtain ⟨u, -, hmem, hx'⟩ := exists_star_cone_mem hS hσ hτσ hxσ
    exact ⟨_, hmem, hx'⟩
  · exact ⟨σ, (hS'.2.2 σ).mpr (Or.inl ⟨hσ, hτσ⟩), hxσ⟩

theorem refines_of_isStar {Δ₀ : RegularFan m} (hA : A.IsRefinement Δ₀) (hS : C.IsStarSubdivision A τ) : C.IsRefinement Δ₀ := by
  unfold RegularFan.IsRefinement at hA ⊢
  refine ⟨(support_eq_of_isStar hS).trans hA.1, fun σ' hσ' => ?_⟩
  obtain ⟨σ'', h'', hsub⟩ := exists_cone_superset_of_isStar hS hσ'
  obtain ⟨σ₁, hσ₁, hsub'⟩ := hA.2 σ'' h''
  exact ⟨σ₁, hσ₁, hsub.trans hsub'⟩

end Desingularization.WeakFactorization.StarSubdivision
