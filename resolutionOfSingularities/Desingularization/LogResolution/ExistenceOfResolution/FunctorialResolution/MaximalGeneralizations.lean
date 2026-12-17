import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk (hU := hU) hxU]
  dsimp only [IsAffineOpen.fromSpecStalk]
  have hgerm : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    have hflat : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
      IsLocalization.flat _ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    exact hflat
  have : IsOpenImmersion hU.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hU
  have hopen : Flat hU.fromSpec := inferInstance
  exact MorphismProperty.comp_mem _ _ _ hgerm hopen

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_fromSpecStalk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFromSpecStalk.{u} :=
  fun X x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.flat_fromSpecStalk X x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_maximal_generalization_iff : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GenericPointsPreimageIffOfFlat.{u} := by
  intro X X' f _ S x'
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · intro y hy hsp
      obtain ⟨y', hy'sp, hfy'⟩ := (Flat.generalizingMap f) hsp
      have hy'S : y' ∈ f ⁻¹' S := by
        show f y' ∈ S
        rw [hfy']
        exact hy
      have h := hmax y' hy'S hy'sp
      subst h
      exact hfy'.symm
    · intro y hfy hsp
      apply hmax y _ hsp
      show f y ∈ S
      rw [hfy]
      exact hx
  · rintro ⟨⟨hx, hmaxS⟩, hfib⟩
    refine ⟨hx, ?_⟩
    intro y hy hsp
    have hsp' : f y ⤳ f x' := hsp.map f.base.hom.continuous
    have hfy : f y = f x' := hmaxS (f y) hy hsp'
    exact hfib y hfy hsp

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
