import Foliation.Compat.FiniteGeneration.SubringAtlas
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Foliation.Compat.FiniteGeneration
variable {K : Type u} [Field K] {r : ℕ} (c : SubringAtlas K r)
instance SubringAtlas.isIntegral_specDiagram_obj (S : NonemptyFinSubset r) : AlgebraicGeometry.IsIntegral (c.specDiagram.obj S) := by
  change AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (c.subring S)))
  infer_instance
private lemma isPreirreducible_range_colimit_ι {n : ℕ} (d : SubringAtlas K n)
    [∀ {S T : NonemptyFinSubset n} (h : S ⟶ T), IsOpenImmersion (d.specDiagram.map h)] [(d.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
    (S : NonemptyFinSubset n) : IsPreirreducible (Set.range (colimit.ι d.specDiagram S)) := by
  rw [← Set.image_univ]
  exact (PreirreducibleSpace.isPreirreducible_univ (X := d.specDiagram.obj S)).image _
    (colimit.ι d.specDiagram S).isOpenEmbedding.continuous.continuousOn
private lemma range_colimit_ι_inter_nonempty {n : ℕ} (d : SubringAtlas K n)
    [∀ {S T : NonemptyFinSubset n} (h : S ⟶ T), IsOpenImmersion (d.specDiagram.map h)] [(d.specDiagram ⋙ Scheme.forget).IsLocallyDirected]
    (S T : NonemptyFinSubset n) : (Set.range (colimit.ι d.specDiagram S) ∩ Set.range (colimit.ι d.specDiagram T)).Nonempty := by
  obtain ⟨z⟩ : Nonempty (d.specDiagram.obj (S.union T)) := inferInstance
  have hS : S.union T ⟶ S := homOfLE (show S.union T ≤ S from Finset.subset_union_left)
  have hT : S.union T ⟶ T := homOfLE (show S.union T ≤ T from Finset.subset_union_right)
  refine ⟨colimit.ι d.specDiagram (S.union T) z, ⟨d.specDiagram.map hS z, ?_⟩, ⟨d.specDiagram.map hT z, ?_⟩⟩
  · rw [← Scheme.Hom.comp_apply, colimit.w]
  · rw [← Scheme.Hom.comp_apply, colimit.w]
theorem gluedIsIntegral : GluedIsIntegral.{u} := by
  intro K _ n d _ _ hne
  obtain ⟨S0⟩ := hne
  have hred : ∀ i, AlgebraicGeometry.IsReduced ((Scheme.IsLocallyDirected.openCover d.specDiagram).X i) :=
    fun i => by
      have : AlgebraicGeometry.IsIntegral (d.specDiagram.obj (show NonemptyFinSubset n from i)) := SubringAtlas.isIntegral_specDiagram_obj d _
      exact (inferInstance : AlgebraicGeometry.IsReduced (d.specDiagram.obj (show NonemptyFinSubset n from i)))
  have : AlgebraicGeometry.IsReduced d.glued :=
    AlgebraicGeometry.IsReduced.of_openCover (X := d.glued) (Scheme.IsLocallyDirected.openCover d.specDiagram)
  have hpre : IsPreirreducible (Set.univ : Set d.glued) := by
    rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
    obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective d.specDiagram x
    obtain ⟨j, yj, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective d.specDiagram y
    have hUj : IsOpen (Set.range (colimit.ι d.specDiagram j)) := (colimit.ι d.specDiagram j).isOpenEmbedding.isOpen_range
    obtain ⟨w, -, hwu, hwj⟩ := isPreirreducible_range_colimit_ι d i u _ hu hUj ⟨_, ⟨xi, rfl⟩, hx⟩ (range_colimit_ι_inter_nonempty d i j)
    obtain ⟨p, -, hp⟩ := isPreirreducible_range_colimit_ι d j u v hu hv ⟨w, hwj, hwu⟩ ⟨_, ⟨yj, rfl⟩, hy⟩
    exact ⟨p, trivial, hp⟩
  have hne' : Nonempty d.glued := ⟨colimit.ι d.specDiagram S0 (Classical.arbitrary _)⟩
  have : IrreducibleSpace d.glued := { isPreirreducible_univ := hpre, toNonempty := hne' }
  exact isIntegral_of_irreducibleSpace_of_isReduced _
end Foliation.Compat.FiniteGeneration
