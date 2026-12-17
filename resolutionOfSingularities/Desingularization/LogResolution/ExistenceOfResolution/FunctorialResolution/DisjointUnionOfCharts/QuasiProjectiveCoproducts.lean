import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.LinearEmbeddings
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.QuasiProjectiveCoproducts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

attribute [local instance] MvPolynomial.gradedAlgebra

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_of_zariski_local_at_source {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtSource P] {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) (hf : P f) (hg : P g) : P (coprod.desc f g) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P) (coprodOpenCover.{u, 0} X Y)]
  rintro (⟨⟩ | ⟨⟩)
  · show P (coprod.inl ≫ coprod.desc f g)
    rwa [coprod.inl_desc]
  · show P (coprod.inr ≫ coprod.desc f g)
    rwa [coprod.inr_desc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coe_coprod_desc_eq_sum_elim {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    (⇑(coprod.desc f g) : ↥(X ⨿ Y) → ↥Z) = Sum.elim ⇑f ⇑g ∘ (coprodMk X Y).symm := by
  funext z
  obtain ⟨s, rfl⟩ := (coprodMk X Y).surjective z
  rcases s with x | y
  · rw [Function.comp_apply, Homeomorph.symm_apply_apply, Sum.elim_inl, coprodMk_inl,
      ← Scheme.Hom.comp_apply, coprod.inl_desc]
  · rw [Function.comp_apply, Homeomorph.symm_apply_apply, Sum.elim_inr, coprodMk_inr,
      ← Scheme.Hom.comp_apply, coprod.inr_desc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isClosedImmersion_coprod_desc_of_disjoint {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [IsClosedImmersion f] [IsClosedImmersion g] (h : ∀ x y, f x ≠ g y) :
    IsClosedImmersion (coprod.desc f g) := by
  have hS : SurjectiveOnStalks (coprod.desc f g) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coprod_desc_of_zariski_local_at_source (P := @SurjectiveOnStalks) f g inferInstance inferInstance
  have hE : Topology.IsClosedEmbedding (⇑(coprod.desc f g) : ↥(X ⨿ Y) → ↥Z) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.coe_coprod_desc_eq_sum_elim]
    refine Topology.IsClosedEmbedding.comp ?_ (coprodMk X Y).symm.isClosedEmbedding
    exact (f.isClosedEmbedding).sumElim g.isClosedEmbedding
      (Sum.elim_injective.2 ⟨f.isClosedEmbedding.injective, g.isClosedEmbedding.injective, h⟩)
  exact { toSurjectiveOnStalks := hS, isClosedEmbedding := hE }

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding (N M : ℕ) : Fin (N + 1) → Fin (N + M + 1 + 1) := fun i => ⟨i.1, by have := i.2; omega⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding (N M : ℕ) : Fin (M + 1) → Fin (N + M + 1 + 1) := fun j => ⟨N + 1 + j.1, by have := j.2; omega⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding_injective (N M : ℕ) : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding N M) := fun a b hab => by
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding, Fin.ext_iff] using hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding_injective (N M : ℕ) : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding N M) := fun a b hab => by
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding, Fin.ext_iff] using hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddings_disjoint (R : Type u) [CommRing R] (N M : ℕ) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim R N) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim R M) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding N M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding_injective N M) x ≠ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding N M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding_injective N M) y := by
  intro h
  refine ProjectiveSpectrum.not_irrelevant_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding N M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding_injective N M) x)
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange.irrelevant_le_span_X R (N + M + 1)).trans ?_)
  rw [Ideal.span_le, Set.range_subset_iff]
  intro k
  by_cases hk : k.1 < N + 1
  · have hk' : k ∉ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding N M) := by
      rintro ⟨j, rfl⟩
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding] at hk
      omega
    rw [h]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.var_mem_linearEmbedding_of_not_mem_range R _ _ y k hk'
  · have hk' : k ∉ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding N M) := by
      rintro ⟨i, rfl⟩
      exact hk i.2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.var_mem_linearEmbedding_of_not_mem_range R _ _ x k hk'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isQuasiProjOver_coprod_desc {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver f) (hg : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver (coprod.desc f g) := by
  obtain ⟨N, j₁, hj₁, e₁⟩ := hf
  obtain ⟨M, j₂, hj₂, e₂⟩ := hg
  have hc : IsClosedImmersion (coprod.desc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding N M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding_injective N M))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding N M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding_injective N M))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.isClosedImmersion_coprod_desc_of_disjoint _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbeddings_disjoint R N M)
  have hm : IsImmersion (coprod.map j₁ j₂) :=
    IsZariskiLocalAtTarget.coprodMap (P := @IsImmersion) j₁ j₂ hj₁ hj₂
  refine ⟨N + M + 1, coprod.map j₁ j₂ ≫ coprod.desc (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding N M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.leftCoordinateEmbedding_injective N M))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding N M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.rightCoordinateEmbedding_injective N M)), inferInstance, ?_⟩
  subst e₁ e₂
  apply coprod.hom_ext <;> simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.linearEmbedding_comp_toSpec]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DisjointUnionOfCharts.QuasiProjectiveCoproducts
