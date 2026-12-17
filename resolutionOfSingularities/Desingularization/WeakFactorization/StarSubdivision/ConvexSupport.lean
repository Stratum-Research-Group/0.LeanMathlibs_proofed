import Desingularization.WeakFactorization.StarSubdivision.StarFunction
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.WeakFactorization

variable {m : ℕ} {Δ₀ A C : RegularFan m} {τ : Finset (Fin m → ℤ)}

def FullConesCover (Δ₀ A : RegularFan m) : Prop :=
  ∀ σ₀ ∈ Δ₀.cones, ∀ x ∈ rationalCone σ₀, ∃ σ ∈ A.cones, rationalCone σ ⊆ rationalCone σ₀ ∧ σ.card = σ₀.card ∧ x ∈ rationalCone σ

def IsStrictlyConvexSupport (Δ₀ A : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) : Prop :=
  ∀ σ₀ ∈ Δ₀.cones, ∀ σ ∈ A.cones, rationalCone σ ⊆ rationalCone σ₀ → σ.card = σ₀.card →
    ∃ ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone σ₀, ψ x ≤ ℓ x ∧ (ψ x = ℓ x ↔ x ∈ rationalCone σ)

theorem generator_cases (hS : C.IsStarSubdivision A τ) {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ C.cones) {r : Fin m → ℤ} (hr : r ∈ σ) :
    r = ∑ v ∈ τ, v ∨ ∃ η ∈ A.cones, r ∈ η := by
  rcases cone_cases_of_isStar hS hσ with ⟨hσA, -⟩ | ⟨ρ, hρ, -, -, rfl⟩
  · exact Or.inr ⟨σ, hσA, hr⟩
  · rcases Finset.mem_insert.mp hr with h | h
    · exact Or.inl h
    · exact Or.inr ⟨ρ, hρ, h⟩

theorem cast_sum_not_mem_cone (hS : C.IsStarSubdivision A τ) {σ : Finset (Fin m → ℤ)} (hσ : σ ∈ A.cones) (hτ : ¬ τ ⊆ σ) :
    _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v) ∉ rationalCone σ := by
  intro hmem
  obtain ⟨u, huτ, huσ⟩ := Finset.not_subset.mp hτ
  have hτA : τ ∈ A.cones := hS.1
  obtain ⟨F⟩ := A.nonempty_frame_of_mem_cones hτA
  have hin : _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v) ∈ rationalCone τ := by
    simpa using cast_sum_mem_cone_union (τ := τ) (∅ : Finset (Fin m → ℤ))
  have hint : _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v) ∈ rationalCone (σ ∩ τ) := by
    rw [← A.4 σ hσ τ hτA]
    exact ⟨hmem, hin⟩
  have hu : u ∉ σ ∩ τ := fun h => huσ (Finset.mem_inter.mp h).1
  have h0 : F.coordinate (_root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v)) u = 0 :=
    (F.ofSubset Finset.inter_subset_right).coordinate_eq_zero_of_not_mem hint hu
  rw [F.coordinate_cast_sum F.subset_range_generator, if_pos huτ] at h0
  exact one_ne_zero h0

theorem full_cone_cases (hA : A.IsRefinement Δ₀) (hS : C.IsStarSubdivision A τ) {σ₀ σ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    (hσ : σ ∈ C.cones) (hsub : rationalCone σ ⊆ rationalCone σ₀) (hcard : σ.card = σ₀.card) :
    (σ ∈ A.cones ∧ ¬ τ ⊆ σ) ∨
    ∃ ρ ∈ A.cones, ∃ u₀ ∈ τ, u₀ ∉ ρ ∧ (∀ u ∈ τ, u ≠ u₀ → u ∈ ρ) ∧ ρ ∪ τ ∈ A.cones ∧
      σ = insert (∑ v ∈ τ, v) ρ ∧ rationalCone (ρ ∪ τ) ⊆ rationalCone σ₀ ∧ (ρ ∪ τ).card = σ₀.card := by
  rcases cone_cases_of_isStar hS hσ with h | ⟨ρ, hρ, hτρ, hρτ, rfl⟩
  · exact Or.inl h
  right
  have hsρ : (∑ v ∈ τ, v) ∉ ρ := fun h => cast_sum_not_mem_cone hS hρ hτρ (cast_mem_cone_of_mem h)
  have hcardσ : (insert (∑ v ∈ τ, v) ρ).card = ρ.card + 1 := Finset.card_insert_of_notMem hsρ
  obtain ⟨F⟩ := A.nonempty_frame_of_mem_cones hρτ
  have hρsum : _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ ρ, v) ∈ rationalCone ρ := by
    simpa using cast_sum_mem_cone_union (τ := ρ) (∅ : Finset (Fin m → ℤ))
  have hxσ : _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v) +
      _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ ρ, v) ∈ rationalCone (insert (∑ v ∈ τ, v) ρ) :=
    add_mem_cone (cast_mem_cone_of_mem (Finset.mem_insert_self _ _)) (cone_mono (Finset.subset_insert _ _) hρsum)
  have hxη : _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v) +
      _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ ρ, v) ∈ rationalCone (ρ ∪ τ) :=
    add_mem_cone (cast_sum_mem_cone_union ρ) (cone_mono Finset.subset_union_left hρsum)
  obtain ⟨η', hη'sub, -, hη'0, hxη'⟩ := exists_face_mem_refinement_subset_cone hA h0 hρτ (hsub hxσ) hxη
  have hτr : (τ : Set (Fin m → ℤ)) ⊆ Set.range F.generator :=
    (Finset.coe_subset.mpr Finset.subset_union_right).trans F.subset_range_generator
  have hρr : (ρ : Set (Fin m → ℤ)) ⊆ Set.range F.generator :=
    (Finset.coe_subset.mpr Finset.subset_union_left).trans F.subset_range_generator
  have hη'eq : η' = ρ ∪ τ := by
    refine Finset.Subset.antisymm hη'sub (fun u hu => ?_)
    by_contra hu'
    have hz : F.coordinate (_root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ τ, v) +
        _root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ ρ, v)) u = 0 :=
      (F.ofSubset hη'sub).coordinate_eq_zero_of_not_mem hxη' hu'
    rw [F.coordinate_add, F.coordinate_cast_sum hτr, F.coordinate_cast_sum hρr] at hz
    rcases Finset.mem_union.mp hu with h | h
    · rw [if_pos h] at hz
      split_ifs at hz <;> norm_num at hz
    · rw [if_pos h] at hz
      split_ifs at hz <;> norm_num at hz
  have hcone : rationalCone (ρ ∪ τ) ⊆ rationalCone σ₀ := hη'eq ▸ hη'0
  have hle : (ρ ∪ τ).card ≤ σ₀.card := card_le_card_of_cone_subset F hcone
  have hlt : ρ.card < (ρ ∪ τ).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_union_left, fun h => hτρ (Finset.union_eq_left.mp h.symm)⟩)
  have hdiff : (τ \ ρ).card + ρ.card = (ρ ∪ τ).card := by
    rw [Finset.union_comm]
    exact Finset.card_sdiff_add_card τ ρ
  have hone : (τ \ ρ).card = 1 := by omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hone
  have haτρ : a ∈ τ \ ρ := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨ρ, hρ, a, (Finset.mem_sdiff.mp haτρ).1, (Finset.mem_sdiff.mp haτρ).2, ?_, hρτ, rfl, hcone, by omega⟩
  intro u hu hua
  by_contra huρ
  have : u ∈ τ \ ρ := Finset.mem_sdiff.mpr ⟨hu, huρ⟩
  rw [ha] at this
  exact hua (Finset.mem_singleton.mp this)

theorem exists_linear_on_star_cone (hS : C.IsStarSubdivision A τ) (hcov : FullConesCover Δ₀ A) {ψ : (Fin m → ℚ) → ℚ} (hψ : IsStrictlyConvexSupport Δ₀ A ψ)
    {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones) {x : Fin m → ℚ} (hx : x ∈ rationalCone σ₀) :
    ∃ σc ∈ C.cones, rationalCone σc ⊆ rationalCone σ₀ ∧ x ∈ rationalCone σc ∧
      ∃ ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ, ∀ y ∈ rationalCone σc, ψ y = ℓ y := by
  obtain ⟨σ, hσA, hσ0, hcard, hxσ⟩ := hcov σ₀ h0 x hx
  obtain ⟨ℓ, hℓ⟩ := hψ σ₀ h0 σ hσA hσ0 hcard
  have hlin : ∀ y ∈ rationalCone σ, ψ y = ℓ y := fun y hy => (hℓ y (hσ0 hy)).2.mpr hy
  by_cases hτ : τ ⊆ σ
  · obtain ⟨u, -, hC, hxC⟩ := exists_star_cone_mem hS hσA hτ hxσ
    have hsub : rationalCone (insert (∑ v ∈ τ, v) (σ.erase u)) ⊆ rationalCone σ := by
      apply cone_subset_cone_of_forall_mem
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · have h := cast_sum_mem_cone_union (τ := τ) σ
        rwa [Finset.union_eq_left.mpr hτ] at h
      · exact cast_mem_cone_of_mem (Finset.mem_of_mem_erase hv)
    exact ⟨_, hC, hsub.trans hσ0, hxC, ℓ, fun y hy => hlin y (hsub hy)⟩
  · have hC : σ ∈ C.cones := (hS.2.2 σ).mpr (Or.inl ⟨hσA, hτ⟩)
    exact ⟨σ, hC, hσ0, hxσ, ℓ, hlin⟩

end Desingularization.WeakFactorization.StarSubdivision
