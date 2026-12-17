import Desingularization.WeakFactorization.StarSubdivision.BasisFrame.Cones
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.WeakFactorization

variable {d : ℕ}

theorem cone_empty : rationalCone (∅ : Finset (Fin d → ℤ)) = {0} := by
  ext x
  rw [cone_eq_setOf_nonneg_combination]
  simp only [Finset.sum_empty, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨0, fun _ => le_rfl, h⟩⟩

namespace BasisFrame
variable {σ : Finset (Fin d → ℤ)} (F : BasisFrame σ)

def ofSubset {t : Finset (Fin d → ℤ)} (h : t ⊆ σ) : BasisFrame t :=
  ⟨F.generator, F.rationalBasis, F.rationalBasis_eq, (Finset.coe_subset.mpr h).trans F.subset_range_generator⟩

@[simp] theorem ofSubset_coordinate {t : Finset (Fin d → ℤ)} (h : t ⊆ σ) : (F.ofSubset h).coordinate = F.coordinate := rfl
@[simp] theorem ofSubset_generator {t : Finset (Fin d → ℤ)} (h : t ⊆ σ) : (F.ofSubset h).generator = F.generator := rfl

theorem coordinate_add (x y : Fin d → ℚ) (u : Fin d → ℤ) : F.coordinate (x + y) u = F.coordinate x u + F.coordinate y u := by
  show F.coordinateLinearMap u (x + y) = F.coordinateLinearMap u x + F.coordinateLinearMap u y
  exact map_add _ _ _

theorem coordinate_smul (t : ℚ) (x : Fin d → ℚ) (u : Fin d → ℤ) : F.coordinate (t • x) u = t * F.coordinate x u := by
  show F.coordinateLinearMap u (t • x) = t * F.coordinateLinearMap u x
  rw [map_smul, smul_eq_mul]

theorem coordinate_finset_sum {ι : Type*} (I : Finset ι) (f : ι → Fin d → ℚ) (u : Fin d → ℤ) :
    F.coordinate (∑ i ∈ I, f i) u = ∑ i ∈ I, F.coordinate (f i) u := by
  show F.coordinateLinearMap u (∑ i ∈ I, f i) = ∑ i ∈ I, F.coordinateLinearMap u (f i)
  exact map_sum _ _ _

theorem coordinate_sum_smul_cast {t : Finset (Fin d → ℤ)} (ht : (t : Set (Fin d → ℤ)) ⊆ Set.range F.generator) (c : (Fin d → ℤ) → ℚ)
    (u : Fin d → ℤ) : F.coordinate (∑ v ∈ t, c v • _root_.Desingularization.WeakFactorization.Fans.toRatVec v) u = if u ∈ t then c u else 0 := by
  rw [coordinate_finset_sum]
  simp_rw [coordinate_smul]
  rw [Finset.sum_congr rfl (fun v hv => by rw [F.coordinate_cast v u (ht (Finset.mem_coe.2 hv))])]
  simp [mul_ite]

theorem coordinate_cast_sum {t : Finset (Fin d → ℤ)} (ht : (t : Set (Fin d → ℤ)) ⊆ Set.range F.generator) (u : Fin d → ℤ) :
    F.coordinate (_root_.Desingularization.WeakFactorization.Fans.toRatVec (∑ v ∈ t, v)) u = if u ∈ t then 1 else 0 := by
  have h := F.coordinate_sum_smul_cast ht (fun _ => 1) u
  simp only [one_smul] at h
  rw [cast_sum, h]

theorem coordinate_eq_zero_of_not_mem {x : Fin d → ℚ} (hx : x ∈ rationalCone σ) {u : Fin d → ℤ} (hu : u ∉ σ) : F.coordinate x u = 0 := by
  by_cases h : u ∈ Set.range F.generator
  · obtain ⟨i, rfl⟩ := h
    exact ((F.mem_cone_iff x).1 hx).2 i hu
  · exact F.coordinate_of_not_mem_range x h

theorem coordinate_nonneg {x : Fin d → ℚ} (hx : x ∈ rationalCone σ) {u : Fin d → ℤ} (hu : u ∈ σ) : 0 ≤ F.coordinate x u := by
  exact ((F.mem_cone_iff x).1 hx).1 u hu

theorem sum_eq_sum_generator (g : (Fin d → ℤ) → (Fin d → ℚ)) :
    ∑ v ∈ σ, g v = ∑ i ∈ Finset.univ.filter (fun i => F.generator i ∈ σ), g (F.generator i) := by
  have hσ : σ = (Finset.univ.filter (fun i => F.generator i ∈ σ)).image F.generator := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := F.subset_range_generator (Finset.mem_coe.2 hv)
      exact ⟨i, by rw [hi]; exact hv, hi⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  conv_lhs => rw [hσ]
  rw [Finset.sum_image (fun i _ j _ h => F.generator_injective h)]

theorem eq_sum_coordinate_smul_of_mem_cone {x : Fin d → ℚ} (hx : x ∈ rationalCone σ) : x = ∑ v ∈ σ, F.coordinate x v • _root_.Desingularization.WeakFactorization.Fans.toRatVec v := by
  have h := F.sum_eq_sum_generator (fun v => F.coordinate x v • Fans.toRatVec v)
  rw [h, Finset.sum_filter]
  conv_lhs => rw [F.eq_sum_coordinate_smul x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with hi
  · rfl
  · rw [F.coordinate_eq_zero_of_not_mem hx hi, zero_smul]

theorem coordinate_eq_of_mem_cone_common_face {t σ' : Finset (Fin d → ℤ)} (ht : t ⊆ σ) (F' : BasisFrame σ') (ht' : t ⊆ σ')
    {x : Fin d → ℚ} (hx : x ∈ rationalCone t) (u : Fin d → ℤ) : F.coordinate x u = F'.coordinate x u := by
  rw [cone_eq_setOf_nonneg_combination] at hx
  obtain ⟨c, -, rfl⟩ := hx
  rw [F.coordinate_sum_smul_cast ((Finset.coe_subset.2 ht).trans F.subset_range_generator),
    F'.coordinate_sum_smul_cast ((Finset.coe_subset.2 ht').trans F'.subset_range_generator)]

theorem cast_ne_zero (F : BasisFrame σ) {v : Fin d → ℤ} (hv : v ∈ σ) : _root_.Desingularization.WeakFactorization.Fans.toRatVec v ≠ 0 := by
  obtain ⟨i, rfl⟩ := F.subset_range_generator (Finset.mem_coe.2 hv)
  rw [← F.rationalBasis_eq i]
  exact F.rationalBasis.ne_zero i

theorem linearIndependent_cast (F : BasisFrame σ) : LinearIndependent ℚ (fun v : (σ : Set (Fin d → ℤ)) => _root_.Desingularization.WeakFactorization.Fans.toRatVec (v : Fin d → ℤ)) := by
  have hf : ∀ v : (σ : Set (Fin d → ℤ)),
      F.generator (Classical.choose (F.subset_range_generator v.2)) = v :=
    fun v => Classical.choose_spec (F.subset_range_generator v.2)
  have key : (fun v : (σ : Set (Fin d → ℤ)) => Fans.toRatVec (v : Fin d → ℤ)) =
      F.rationalBasis ∘ (fun v => Classical.choose (F.subset_range_generator v.2)) := by
    funext v
    rw [Function.comp_apply, F.rationalBasis_eq, hf v]
  rw [key]
  refine F.rationalBasis.linearIndependent.comp _ (fun v w h => ?_)
  have h' := congrArg F.generator h
  simp only [hf] at h'
  exact Subtype.ext h'

end BasisFrame

section
variable {m : ℕ}

theorem _root_.Desingularization.WeakFactorization.RegularFan.mem_of_cast_mem_cone (A : RegularFan m) {η₁ η : Finset (Fin m → ℤ)} (h1 : η₁ ∈ A.cones) (hη : η ∈ A.cones)
    {v : Fin m → ℤ} (hv : v ∈ η₁) (hvη : _root_.Desingularization.WeakFactorization.Fans.toRatVec v ∈ rationalCone η) : v ∈ η := by
  obtain ⟨F⟩ := A.nonempty_frame_of_mem_cones h1
  have hmem : Fans.toRatVec v ∈ rationalCone (η₁ ∩ η) := by
    rw [← A.cone_inter η₁ h1 η hη]
    exact ⟨cast_mem_cone_of_mem hv, hvη⟩
  by_contra hvn
  have h0 := (F.ofSubset Finset.inter_subset_left).coordinate_eq_zero_of_not_mem hmem
    (u := v) (fun h => hvn (Finset.mem_inter.1 h).2)
  rw [BasisFrame.ofSubset_coordinate, F.coordinate_cast v v (F.subset_range_generator (Finset.mem_coe.2 hv)),
    if_pos rfl] at h0
  exact one_ne_zero h0

theorem sum_not_mem_of_two_le_card {σ τ : Finset (Fin m → ℤ)} (F : BasisFrame σ) (hτ : τ ⊆ σ) (h2 : 2 ≤ τ.card) :
    (∑ v ∈ τ, v) ∉ σ := by
  intro hw
  have hτ' : (τ : Set (Fin m → ℤ)) ⊆ Set.range F.generator :=
    (Finset.coe_subset.2 hτ).trans F.subset_range_generator
  have hwr : (∑ v ∈ τ, v) ∈ Set.range F.generator := F.subset_range_generator (Finset.mem_coe.2 hw)
  have key : ∀ u, u ∈ τ ↔ (∑ v ∈ τ, v) = u := by
    intro u
    have e1 := F.coordinate_cast_sum hτ' u
    rw [F.coordinate_cast _ u hwr] at e1
    by_cases hu : u ∈ τ <;> by_cases hwu : (∑ v ∈ τ, v) = u <;> simp [hu, hwu] at e1 ⊢
  have hsing : τ = {∑ v ∈ τ, v} := by
    ext u
    rw [key u, Finset.mem_singleton, eq_comm]
  have hc := congrArg Finset.card hsing
  rw [Finset.card_singleton] at hc
  omega

private theorem mem_cone_face_iff_aux {σ τ : Finset (Fin m → ℤ)} (G : BasisFrame σ) (hτ : τ ⊆ σ)
    {y : Fin m → ℚ} (hy : y ∈ rationalCone σ) :
    y ∈ rationalCone τ ↔ ∀ u ∈ σ, u ∉ τ → G.coordinate y u = 0 := by
  constructor
  · intro h u _ hu
    have h' := (G.ofSubset hτ).coordinate_eq_zero_of_not_mem h hu
    rwa [BasisFrame.ofSubset_coordinate] at h'
  · intro h
    rw [(G.ofSubset hτ).mem_cone_iff y]
    simp only [BasisFrame.ofSubset_coordinate, BasisFrame.ofSubset_generator]
    refine ⟨fun v hv => G.coordinate_nonneg hy (hτ hv), fun i hi => ?_⟩
    by_cases hs : G.generator i ∈ σ
    · exact h _ hs hi
    · exact G.coordinate_eq_zero_of_not_mem hy hs

theorem exists_face_mem_refinement_subset_cone {Δ₀ A : RegularFan m} (hA : A.IsRefinement Δ₀) {σ₀ : Finset (Fin m → ℤ)} (h0 : σ₀ ∈ Δ₀.cones)
    {η : Finset (Fin m → ℤ)} (hη : η ∈ A.cones) {x : Fin m → ℚ} (hx0 : x ∈ rationalCone σ₀) (hxη : x ∈ rationalCone η) :
    ∃ η' ⊆ η, η' ∈ A.cones ∧ rationalCone η' ⊆ rationalCone σ₀ ∧ x ∈ rationalCone η' := by
  obtain ⟨F⟩ := A.nonempty_frame_of_mem_cones hη
  have hnn : ∀ v, 0 ≤ F.coordinate x v := fun v => by
    by_cases hv : v ∈ η
    · exact F.coordinate_nonneg hxη hv
    · exact (F.coordinate_eq_zero_of_not_mem hxη hv).ge
  have hxsum : x = ∑ w ∈ η.filter (fun v => 0 < F.coordinate x v),
      F.coordinate x w • Fans.toRatVec w := by
    rw [Finset.sum_filter_of_ne]
    · exact F.eq_sum_coordinate_smul_of_mem_cone hxη
    · intro v _ hne
      exact lt_of_le_of_ne (hnn v) (fun h => hne (by rw [← h, zero_smul]))
  have hxη' : x ∈ rationalCone (η.filter (fun v => 0 < F.coordinate x v)) := by
    rw [cone_eq_setOf_nonneg_combination]
    exact ⟨fun v => F.coordinate x v, hnn, hxsum⟩
  have hA' : η.filter (fun v => 0 < F.coordinate x v) ∈ A.cones :=
    A.face_mem η hη _ (Finset.filter_subset _ _)
  refine ⟨_, Finset.filter_subset _ _, hA', ?_, hxη'⟩
  obtain ⟨-, hA2⟩ := hA
  obtain ⟨σ, hσ, hsub⟩ := hA2 _ hA'
  obtain ⟨G⟩ := Δ₀.nonempty_frame_of_mem_cones hσ
  have hxσ : x ∈ rationalCone σ := hsub hxη'
  have hxi : x ∈ rationalCone (σ ∩ σ₀) := by
    rw [← Δ₀.cone_inter σ hσ σ₀ h0]
    exact ⟨hxσ, hx0⟩
  have hG0 := (mem_cone_face_iff_aux G Finset.inter_subset_left hxσ).1 hxi
  refine Set.Subset.trans (cone_subset_cone_of_forall_mem (t := σ ∩ σ₀) (fun v hv => ?_))
    (cone_mono Finset.inter_subset_right)
  have hvσ : Fans.toRatVec v ∈ rationalCone σ := hsub (cast_mem_cone_of_mem hv)
  rw [mem_cone_face_iff_aux G Finset.inter_subset_left hvσ]
  intro u hu hu'
  have h0u := hG0 u hu hu'
  rw [hxsum, G.coordinate_finset_sum] at h0u
  simp only [G.coordinate_smul] at h0u
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => mul_nonneg (hnn w)
      (G.coordinate_nonneg (hsub (cast_mem_cone_of_mem hw)) hu))).1 h0u v hv
  rcases mul_eq_zero.1 hterm with h | h
  · exact absurd h (Finset.mem_filter.1 hv).2.ne'
  · exact h

theorem card_le_card_of_cone_subset {σ σ₀ : Finset (Fin m → ℤ)} (F : BasisFrame σ) (h : rationalCone σ ⊆ rationalCone σ₀) :
    σ.card ≤ σ₀.card := by
  classical
  have hspan : Submodule.span ℚ (Set.range (fun v : (σ : Set (Fin m → ℤ)) => Fans.toRatVec (v : Fin m → ℤ))) ≤
      Submodule.span ℚ ((σ₀.image Fans.toRatVec : Finset (Fin m → ℚ)) : Set (Fin m → ℚ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    have hv : Fans.toRatVec (v : Fin m → ℤ) ∈ rationalCone σ₀ := h (cast_mem_cone_of_mem (Finset.mem_coe.1 v.2))
    rw [cone_eq_setOf_nonneg_combination] at hv
    obtain ⟨c, -, hc⟩ := hv
    show Fans.toRatVec (v : Fin m → ℤ) ∈ _
    rw [hc]
    refine Submodule.sum_mem _ (fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rw [Finset.coe_image]
    exact Set.mem_image_of_mem _ hw
  have key : Fintype.card ((σ : Set (Fin m → ℤ))) ≤ σ₀.card := by
    rw [← finrank_span_eq_card F.linearIndependent_cast]
    exact (Submodule.finrank_mono hspan).trans ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  simpa using key

end

end Desingularization.WeakFactorization.StarSubdivision
