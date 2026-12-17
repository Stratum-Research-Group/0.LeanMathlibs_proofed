import Desingularization.WeakFactorization.StarSubdivision.Support
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.WeakFactorization

variable {m : ℕ}

noncomputable def starFunction (A : RegularFan m) (τ : Finset (Fin m → ℤ)) (x : Fin m → ℚ) : ℚ :=
  if h : ∃ σ ∈ A.cones, τ ⊆ σ ∧ x ∈ rationalCone σ then
    (if hne : τ.Nonempty then
      τ.inf' hne (fun u => (Classical.choice (A.nonempty_frame_of_mem_cones (Classical.choose_spec h).1)).coordinate x u) else 0)
  else 0

variable {A C : RegularFan m} {τ : Finset (Fin m → ℤ)}

private theorem coordinate_sum_smul_cast {σ s : Finset (Fin m → ℤ)} (F : BasisFrame σ) (hs : s ⊆ σ)
    (c : (Fin m → ℤ) → ℚ) (u : Fin m → ℤ) :
    F.coordinate (∑ v ∈ s, c v • Fans.toRatVec v) u = if u ∈ s then c u else 0 := by
  rw [← BasisFrame.coordinateLinearMap_apply, map_sum]
  have key : ∀ v ∈ s, F.coordinateLinearMap u (c v • Fans.toRatVec v) = if v = u then c v else 0 := by
    intro v hv
    rw [map_smul, BasisFrame.coordinateLinearMap_apply,
      BasisFrame.coordinate_cast F v u (F.subset_range_generator (Finset.mem_coe.2 (hs hv))), smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']

private theorem coordinate_eq_of_mem_cones {σ₁ σ₂ : Finset (Fin m → ℤ)} (h₁ : σ₁ ∈ A.cones) (h₂ : σ₂ ∈ A.cones)
    (F₁ : BasisFrame σ₁) (F₂ : BasisFrame σ₂) {x : Fin m → ℚ} (hx₁ : x ∈ rationalCone σ₁)
    (hx₂ : x ∈ rationalCone σ₂) {u : Fin m → ℤ} (hu₁ : u ∈ σ₁) (hu₂ : u ∈ σ₂) :
    F₁.coordinate x u = F₂.coordinate x u := by
  have hx : x ∈ rationalCone (σ₁ ∩ σ₂) := by
    rw [← A.4 σ₁ h₁ σ₂ h₂]
    exact ⟨hx₁, hx₂⟩
  rw [cone_eq_setOf_nonneg_combination] at hx
  obtain ⟨c, -, rfl⟩ := hx
  rw [coordinate_sum_smul_cast F₁ Finset.inter_subset_left, coordinate_sum_smul_cast F₂ Finset.inter_subset_right]

private theorem inf'_coordinate_eq_zero {σ σ₀ : Finset (Fin m → ℤ)} (hσ : σ ∈ A.cones) (hσ₀ : σ₀ ∈ A.cones)
    (hτσ : ¬ τ ⊆ σ) {x : Fin m → ℚ} (hx : x ∈ rationalCone σ) (hx₀ : x ∈ rationalCone σ₀)
    (F : BasisFrame σ₀) (hne : τ.Nonempty) : τ.inf' hne (fun u => F.coordinate x u) = 0 := by
  have hxi : x ∈ rationalCone (σ₀ ∩ σ) := by
    rw [← A.4 σ₀ hσ₀ σ hσ]
    exact ⟨hx₀, hx⟩
  rw [cone_eq_setOf_nonneg_combination] at hxi
  obtain ⟨c, hc, rfl⟩ := hxi
  obtain ⟨u, hu, huσ⟩ := Finset.not_subset.mp hτσ
  apply le_antisymm
  · refine (Finset.inf'_le _ hu).trans (le_of_eq ?_)
    rw [coordinate_sum_smul_cast F Finset.inter_subset_left]
    simp [huσ]
  · refine Finset.le_inf' hne _ fun v _ => ?_
    rw [coordinate_sum_smul_cast F Finset.inter_subset_left]
    split_ifs
    · exact hc v
    · exact le_rfl

private theorem coordinate_cast_sum_of_mem {σ : Finset (Fin m → ℤ)} (F : BasisFrame σ) (hτ : τ ⊆ σ)
    {u : Fin m → ℤ} (hu : u ∈ τ) : F.coordinate (Fans.toRatVec (∑ v ∈ τ, v)) u = 1 := by
  have h : Fans.toRatVec (∑ v ∈ τ, v) = ∑ v ∈ τ, (fun _ => (1 : ℚ)) v • Fans.toRatVec v := by
    rw [cast_sum τ (fun v => v)]
    simp
  rw [h, coordinate_sum_smul_cast F hτ, if_pos hu]

theorem starFunction_eq_inf_coordinate {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ A.cones) (hτ : τ ⊆ σ) {x : Fin m → ℚ} (hx : x ∈ rationalCone σ)
    (F : BasisFrame σ) (hne : τ.Nonempty) : starFunction A τ x = τ.inf' hne (fun u => F.coordinate x u) := by
  have h : ∃ σ ∈ A.cones, τ ⊆ σ ∧ x ∈ rationalCone σ := ⟨σ, hσ, hτ, hx⟩
  unfold starFunction
  rw [dif_pos h, dif_pos hne]
  refine le_antisymm (Finset.le_inf' hne _ fun u hu => ?_) (Finset.le_inf' hne _ fun u hu => ?_)
  · refine (Finset.inf'_le _ hu).trans (le_of_eq ?_)
    exact coordinate_eq_of_mem_cones (Classical.choose_spec h).1 hσ _ F (Classical.choose_spec h).2.2 hx
      ((Classical.choose_spec h).2.1 hu) (hτ hu)
  · refine (Finset.inf'_le _ hu).trans (le_of_eq ?_)
    exact coordinate_eq_of_mem_cones hσ (Classical.choose_spec h).1 F _ hx (Classical.choose_spec h).2.2
      (hτ hu) ((Classical.choose_spec h).2.1 hu)

theorem starFunction_eq_zero {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ A.cones) (hτ : ¬ τ ⊆ σ) {x : Fin m → ℚ}
    (hx : x ∈ rationalCone σ) : starFunction A τ x = 0 := by
  unfold starFunction
  split_ifs with h hne
  · exact inf'_coordinate_eq_zero hσ (Classical.choose_spec h).1 hτ hx (Classical.choose_spec h).2.2 _ hne
  · rfl
  · rfl

theorem starFunction_linear_on_cone (hS : C.IsStarSubdivision A τ) {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ C.cones) :
    ∃ l : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone σ, starFunction A τ x = l x := by
  rcases cone_cases_of_isStar hS hσ with ⟨hσA, hτσ⟩ | ⟨ρ, hρ, hτρ, hρτ, rfl⟩
  · exact ⟨0, fun x hx => by simpa using starFunction_eq_zero hσA hτσ hx⟩
  · obtain ⟨u₀, hu₀, hu₀ρ⟩ := Finset.not_subset.mp hτρ
    obtain ⟨F⟩ := A.nonempty_frame_of_mem_cones hρτ
    refine ⟨F.coordinateLinearMap u₀, fun x hx => ?_⟩
    have hτ₀ : τ ⊆ ρ ∪ τ := Finset.subset_union_right
    have hne : τ.Nonempty := ⟨u₀, hu₀⟩
    have hsub : rationalCone (insert (∑ v ∈ τ, v) ρ) ⊆ rationalCone (ρ ∪ τ) := by
      apply cone_subset_cone_of_forall_mem
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact cast_sum_mem_cone_union ρ
      · exact cast_mem_cone_of_mem (Finset.mem_union_left _ hv)
    rw [starFunction_eq_inf_coordinate hρτ hτ₀ (hsub hx) F hne, BasisFrame.coordinateLinearMap_apply]
    apply le_antisymm (Finset.inf'_le _ hu₀)
    refine Finset.le_inf' hne _ fun u hu => ?_
    rw [cone_eq_setOf_nonneg_combination] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    rw [← BasisFrame.coordinateLinearMap_apply, ← BasisFrame.coordinateLinearMap_apply, map_sum, map_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (hc v)
    rw [BasisFrame.coordinateLinearMap_apply, BasisFrame.coordinateLinearMap_apply]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [coordinate_cast_sum_of_mem F hτ₀ hu₀, coordinate_cast_sum_of_mem F hτ₀ hu]
    · have hvr : v ∈ Set.range F.generator :=
        F.subset_range_generator (Finset.mem_coe.2 (Finset.mem_union_left _ hv))
      have hne' : v ≠ u₀ := fun h => hu₀ρ (h ▸ hv)
      rw [BasisFrame.coordinate_cast F v u₀ hvr, BasisFrame.coordinate_cast F v u hvr, if_neg hne']
      split_ifs <;> norm_num

theorem starFunction_cast_generator (hS : C.IsStarSubdivision A τ) {η : Finset (Fin m → ℤ)} (hη : η ∈ A.cones) {v : Fin m → ℤ} (hv : v ∈ η) :
    starFunction A τ (_root_.Desingularization.WeakFactorization.Fans.toRatVec v) = 0 := by
  unfold RegularFan.IsStarSubdivision at hS
  have hvA : ({v} : Finset (Fin m → ℤ)) ∈ A.cones := A.2 η hη {v} (Finset.singleton_subset_iff.mpr hv)
  refine starFunction_eq_zero hvA (fun hsub => ?_) (cast_mem_cone_of_mem (Finset.mem_singleton_self v))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_singleton] at h1
  omega

theorem starFunction_cast_sum (hS : C.IsStarSubdivision A τ) : starFunction A τ (_root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v)) = 1 := by
  unfold RegularFan.IsStarSubdivision at hS
  obtain ⟨hτA, hcard, -⟩ := hS
  have hne : τ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨F⟩ := A.nonempty_frame_of_mem_cones hτA
  have hx : Fans.toRatVec (∑ v ∈ τ, v) ∈ rationalCone τ := by
    simpa using cast_sum_mem_cone_union (τ := τ) ∅
  rw [starFunction_eq_inf_coordinate hτA (Finset.Subset.refl _) hx F hne]
  apply le_antisymm
  · obtain ⟨u, hu⟩ := id hne
    exact (Finset.inf'_le _ hu).trans (coordinate_cast_sum_of_mem F (Finset.Subset.refl _) hu).le
  · exact Finset.le_inf' hne _ fun u hu => (coordinate_cast_sum_of_mem F (Finset.Subset.refl _) hu).ge

theorem exists_uniform_pos_bound {α : Type*} (T : Finset α) (P : α → ℚ → Prop)
    (h : ∀ t ∈ T, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → P t ε) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t ∈ T, P t ε := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun ε _ _ t ht => by simp at ht⟩
  | @insert a T ha ih =>
    obtain ⟨ε₁, hε₁, h₁⟩ := h a (Finset.mem_insert_self a T)
    obtain ⟨ε₂, hε₂, h₂⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact h₁ ε hε (hle.trans (min_le_left _ _))
    · exact h₂ ε hε (hle.trans (min_le_right _ _)) t ht

theorem exists_pos_add_mul_pos {g h : ℚ} (hg : 0 < g) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → 0 < g + ε * h := by
  refine ⟨g / (|h| + 1), by positivity, fun ε hε hle => ?_⟩
  have h1 : ε * (|h| + 1) ≤ g := by rwa [le_div_iff₀ (by positivity)] at hle
  have h2 : -|h| ≤ h := neg_abs_le h
  nlinarith [mul_le_mul_of_nonneg_left h2 hε.le, abs_nonneg h]

end Desingularization.WeakFactorization.StarSubdivision
