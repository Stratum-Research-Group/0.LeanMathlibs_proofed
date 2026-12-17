import Foliation.Compat.FiniteGeneration.SubringAtlas
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Foliation.Compat.FiniteGeneration
instance NonemptyFinSubset.instFinite (r : ℕ) : Finite (NonemptyFinSubset r) := by unfold NonemptyFinSubset; infer_instance
variable {K : Type u} [Field K]
lemma finiteType_codRestrict {A : Type u} [CommRing A] (ψ : A →+* K) (R : Subring K) (h : ∀ a, ψ a ∈ R)
    (s : Finset K) (hR : R = Subring.closure (Set.range ψ ∪ (s : Set K))) :
    (ψ.codRestrict R h).FiniteType := by
  let _ := (ψ.codRestrict R h).toAlgebra
  have hs : ∀ x ∈ s, x ∈ R := fun x hx => hR.symm.le (Subring.subset_closure (Or.inr hx))
  have hT : (Subtype.val ⁻¹' (s : Set K) : Set R).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn s.finite_toSet
  refine ⟨⟨hT.toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset, eq_top_iff]
  intro x _
  have key : Subring.closure (Set.range ψ ∪ (s : Set K)) ≤
      (Algebra.adjoin A (Subtype.val ⁻¹' (s : Set K) : Set R)).toSubring.map R.subtype := by
    rw [Subring.closure_le]
    rintro z (⟨a, rfl⟩ | hz)
    · exact Subring.mem_map.2 ⟨algebraMap A R a, Subalgebra.algebraMap_mem _ a, rfl⟩
    · exact Subring.mem_map.2 ⟨⟨z, hs z hz⟩, Algebra.subset_adjoin (show _ ∈ Subtype.val ⁻¹' (s : Set K) from hz), rfl⟩
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (key (hR.le x.2))
  have : y = x := Subtype.ext hyx
  subst this
  exact hy
namespace SubringAtlas
variable {r : ℕ} (c : SubringAtlas K r) [∀ {S T : NonemptyFinSubset r} (h : S ⟶ T), IsOpenImmersion (c.specDiagram.map h)]
    [(c.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
lemma compactSpace_glued : CompactSpace c.glued := by
  refine ⟨?_⟩
  have hU : (Set.univ : Set c.glued) = ⋃ S, Set.range (colimit.ι c.specDiagram S) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    obtain ⟨S, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective c.specDiagram x
    exact ⟨S, y, hy⟩
  rw [hU]
  exact isCompact_iUnion fun S => by
    have : IsAffine (c.specDiagram.obj S) := by dsimp [specDiagram]; infer_instance
    exact isCompact_range (colimit.ι c.specDiagram S).continuous
end SubringAtlas
set_option backward.isDefEq.respectTransparency false in
theorem toSpecFiniteType : ToSpecFiniteType.{u} := by
  intro K _ r c _ _ A _ ψ h hfin
  have := c.compactSpace_glued
  constructor
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType)
      (Scheme.IsLocallyDirected.openCover c.specDiagram)]
    intro S
    simp only [Scheme.IsLocallyDirected.openCover_f]
    rw [SubringAtlas.toSpec, colimit.ι_desc]
    dsimp only
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    obtain ⟨s, hs⟩ := hfin S
    exact finiteType_codRestrict ψ (c.subring S) (h S) s hs
  · exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
end Foliation.Compat.FiniteGeneration
