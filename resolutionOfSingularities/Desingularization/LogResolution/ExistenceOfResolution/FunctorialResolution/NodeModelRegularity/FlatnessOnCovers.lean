import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ReducedFibers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.FlatnessOnCovers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

section

variable {A : Type u} [CommRing A] (S : Submonoid A) (L : Type u) [CommRing L] [Algebra A L] [IsLocalization S L]
include S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_specLocalization : Flat (Spec.map (CommRingCat.ofHom (algebraMap A L))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact (RingHom.flat_algebraMap_iff).mpr (IsLocalization.flat L S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_specLocalization (x : Spec (CommRingCat.of L)) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap A L))).stalkMap x) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_specLocalization S L
  have := IsPreimmersion.of_isLocalization (R := A) S (S := L)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isIso_stalkMap_of_flat_of_preimmersion _ x

variable {X : Scheme.{u}} (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_specLocalization_comp : Flat (Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ j) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_specLocalization S L
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_specLocalization_comp (x : Spec (CommRingCat.of L)) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ j).stalkMap x) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_specLocalization S L x
  have h2 : IsIso (j.stalkMap ((Spec.map (CommRingCat.ofHom (algebraMap A L))) x)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  rw [Scheme.Hom.stalkMap_comp]
  exact IsIso.comp_isIso' h2 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.quasiCompact_specLocalization_comp [IsLocallyNoetherian X] : QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ j) := by
  infer_instance

end

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} (U : ι → Scheme.{u}) (j : ∀ i, U i ⟶ X)
  [∀ i, IsOpenImmersion (j i)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_of_openImmersion (i : ι) (x' : U i) (h : IsIso ((j i ≫ f).stalkMap x')) :
    IsIso (f.stalkMap (j i x')) := by
  rw [Scheme.Hom.stalkMap_comp] at h
  have h2 : IsIso ((j i).stalkMap x') := (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f.stalkMap ((j i) x')) ((j i).stalkMap x') h2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_stalkMap_of_openImmersion (i : ι) (x' : U i) (h : ((j i ≫ f).stalkMap x').hom.Flat) :
    (f.stalkMap (j i x')).hom.Flat := by
  rw [Scheme.Hom.stalkMap_comp] at h
  have e : f.stalkMap (j i x') =
      (f.stalkMap ((j i) x') ≫ (j i).stalkMap x') ≫ inv ((j i).stalkMap x') := by simp
  rw [e, CommRingCat.hom_comp]
  refine RingHom.Flat.comp h (RingHom.Flat.of_bijective ?_)
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

variable (hcov : ∀ x : X, ∃ i, x ∈ Set.range (j i))
include hcov

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_of_openCover (h : ∀ i (x' : U i), IsIso ((j i ≫ f).stalkMap x')) (x : X) :
    IsIso (f.stalkMap x) := by
  obtain ⟨i, x', rfl⟩ := hcov x
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.isIso_stalkMap_of_openImmersion f U j i x' (h i x')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_of_openCover (h : ∀ i, Flat (j i ≫ f)) : Flat f := by
  rw [Flat.iff_flat_stalkMap]
  intro x
  obtain ⟨i, x', rfl⟩ := hcov x
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.flat_stalkMap_of_openImmersion f U j i x' (Flat.stalkMap _ x')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.quasiCompact_of_finite_openCover [Finite ι] (h : ∀ i, QuasiCompact (j i ≫ f)) : QuasiCompact f := by
  constructor
  intro V hV hc
  have e : (f : X → Y) ⁻¹' V = ⋃ i, (j i : U i → X) '' ((j i ≫ f : U i → Y) ⁻¹' V) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      obtain ⟨i, x', rfl⟩ := hcov x
      exact ⟨i, x', by simpa using hx, rfl⟩
    · rintro ⟨i, x', hx', rfl⟩
      simpa using hx'
  rw [e]
  exact isCompact_iUnion fun i =>
    ((h i).isCompact_preimage V hV hc).image (j i).continuous

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelRegularity.FlatnessOnCovers
