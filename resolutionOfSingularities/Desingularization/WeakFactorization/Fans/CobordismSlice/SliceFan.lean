import Desingularization.WeakFactorization.Fans.CobordismSlice.UpperBoundaryExistence
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.CobordismSlice
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ} {S : SimplicialFan (m + 1)} {Δ₀ Δ Δ' : RegularFan m} {F : (Fin (m + 1) → ℚ) → ℚ} {a : ℚ}

theorem mem_sliceCones {ρ : Finset (Fin m → ℤ)} :
    ρ ∈ sliceCones S F a ↔ ∃ σ ∈ S.cones, ProjectionIndependent σ ∧ rationalCone σ ⊆ fiberMaxLocus S F a ∧ projImage σ = ρ := by
  constructor
  · intro h
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hσS, hi, hsub⟩ := Finset.mem_filter.1 hσ
    exact ⟨σ, hσS, hi, hsub, rfl⟩
  · rintro ⟨σ, hσS, hi, hsub, rfl⟩
    exact Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨hσS, hi, hsub⟩, rfl⟩

theorem mem_regularFan_support {D : RegularFan m} {z : Fin m → ℚ} : z ∈ D.support ↔ ∃ σ ∈ D.cones, z ∈ rationalCone σ := by
  simp only [RegularFan.support, Set.mem_iUnion, exists_prop]

noncomputable def sliceFan (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hn : ProjectionNonsingular S)
    (hw : ¬ IsWallValue S F a) : RegularFan m where
  cones := sliceCones S F a
  face_mem := by
    intro σ hσ τ hτ
    obtain ⟨σt, hσt, hi, htop, rfl⟩ := mem_sliceCones.1 hσ
    refine mem_sliceCones.2 ⟨σt.filter (fun v => primitiveProjection v ∈ τ), S.subset_mem σt hσt _ (Finset.filter_subset _ _),
      _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.ProjectionIndependent.mono hi (Finset.filter_subset _ _), (_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.cone_mono (Finset.filter_subset _ _)).trans htop, primitiveImage_filter hτ⟩
  unimodular := by
    intro σ hσ
    obtain ⟨σt, hσt, hi, _, rfl⟩ := mem_sliceCones.1 hσ
    exact hn σt hσt hi
  cone_inter := by
    intro σ hσ τ hτ
    obtain ⟨σt, hσt, hi, htop, rfl⟩ := mem_sliceCones.1 hσ
    obtain ⟨τt, hτt, hj, htop', rfl⟩ := mem_sliceCones.1 hτ
    apply Set.Subset.antisymm
    · rintro z ⟨hz1, hz2⟩
      rw [cone_primitiveImage hi] at hz1
      rw [cone_primitiveImage hj] at hz2
      obtain ⟨x, hx, rfl⟩ := hz1
      obtain ⟨y, hy, hxy⟩ := hz2
      have he : y = x := upperBoundary_unique hc hF hw (htop' hy) (htop hx) hxy
      subst he
      have hxi : y ∈ rationalCone (σt ∩ τt) := by rw [← S.cone_inter σt hσt τt hτt]; exact ⟨hx, hy⟩
      have : projRat y ∈ rationalCone (projImage (σt ∩ τt)) := by
        rw [cone_primitiveImage (_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.ProjectionIndependent.mono hi Finset.inter_subset_left)]; exact ⟨y, hxi, rfl⟩
      exact _root_.Desingularization.WeakFactorization.Fans.CobordismSlice.cone_mono (Finset.image_inter_subset _ _ _) this
    · exact Set.subset_inter (_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.cone_mono Finset.inter_subset_left) (_root_.Desingularization.WeakFactorization.Fans.CobordismSlice.cone_mono Finset.inter_subset_right)

theorem sliceFan_cones (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hn : ProjectionNonsingular S) (hw : ¬ IsWallValue S F a) :
    (sliceFan hc hF hn hw).cones = sliceCones S F a := rfl

theorem projection_mem_support (hc : IsToricCobordism S Δ Δ') {x : Fin (m + 1) → ℚ} (hx : x ∈ S.support) : projRat x ∈ Δ.support := by
  obtain ⟨y₁, hy₁, y₂, _, hp, _, _, _⟩ := (hc.mem_support_iff x).1 hx
  simp only [lowerBoundary, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hy₁
  obtain ⟨σ, hσ, hyσ⟩ := hy₁
  rw [← hp]
  refine mem_regularFan_support.2 ⟨projImage σ, ?_, ?_⟩
  · rw [← hc.lower_image_eq]
    exact Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨hσ.1, hσ⟩, rfl⟩
  · rw [cone_primitiveImage (hc.lower_projectionIndependent σ hσ)]
    exact ⟨y₁, hyσ, rfl⟩

private lemma aux_mem_support_of_mem_cone {σ : Finset (Fin (m + 1) → ℤ)} (hσ : σ ∈ S.cones) {x : Fin (m + 1) → ℚ}
    (hx : x ∈ rationalCone σ) : x ∈ S.support := by
  simp only [SimplicialFan.support, Set.mem_iUnion, exists_prop]
  exact ⟨σ, hσ, hx⟩

theorem exists_projection_eq (hc : IsToricCobordism S Δ Δ') {z : Fin m → ℚ} (hz : z ∈ Δ.support) :
    ∃ x ∈ S.support, projRat x = z := by
  obtain ⟨σ₀, hσ₀, hzσ⟩ := mem_regularFan_support.1 hz
  rw [← hc.lower_image_eq] at hσ₀
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hσ₀
  have hL := (Finset.mem_filter.1 hσ).2
  rw [cone_primitiveImage (hc.lower_projectionIndependent σ hL)] at hzσ
  obtain ⟨x, hx, rfl⟩ := hzσ
  exact ⟨x, aux_mem_support_of_mem_cone hL.1 hx, rfl⟩

theorem sliceFan_support (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hn : ProjectionNonsingular S) (hw : ¬ IsWallValue S F a) :
    (sliceFan hc hF hn hw).support = Δ.support := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨ρ, hρ, hzρ⟩ := mem_regularFan_support.1 hz
    rw [sliceFan_cones] at hρ
    obtain ⟨σ, _, hi, htop, rfl⟩ := mem_sliceCones.1 hρ
    rw [cone_primitiveImage hi] at hzρ
    obtain ⟨x, hx, rfl⟩ := hzρ
    exact projection_mem_support hc (mem_upperBoundary.1 (htop hx)).1
  · intro z hz
    obtain ⟨x₀, hx₀, rfl⟩ := exists_projection_eq hc hz
    obtain ⟨x, hx, hxp⟩ := exists_mem_upperBoundary_of_mem_support hc hF hw hx₀
    obtain ⟨τ, hτ, hi, hxτ, hsub⟩ := exists_face_subset_upperBoundary hc hF hw hx
    refine mem_regularFan_support.2 ⟨projImage τ, ?_, ?_⟩
    · rw [sliceFan_cones]
      exact mem_sliceCones.2 ⟨τ, hτ, hi, hsub, rfl⟩
    · rw [cone_primitiveImage hi, ← hxp]
      exact ⟨x, hxτ, rfl⟩

theorem sliceFan_refines (hΔ : Δ.IsRefinement Δ₀) (hc : IsToricCobordism S Δ Δ') (hF : IsProjectiveToricCobordism S Δ₀ F) (hn : ProjectionNonsingular S)
    (hw : ¬ IsWallValue S F a) : (sliceFan hc hF hn hw).IsRefinement Δ₀ := by
  refine ⟨(sliceFan_support hc hF hn hw).trans hΔ.1, ?_⟩
  intro ρ hρ
  rw [sliceFan_cones] at hρ
  obtain ⟨σ, hσ, hi, _, rfl⟩ := mem_sliceCones.1 hρ
  obtain ⟨σ₀, hσ₀, hsub⟩ := hF.lies_over σ hσ
  refine ⟨σ₀, hσ₀, ?_⟩
  rw [cone_primitiveImage hi]
  exact hsub

end Desingularization.WeakFactorization.Fans.CobordismSlice
