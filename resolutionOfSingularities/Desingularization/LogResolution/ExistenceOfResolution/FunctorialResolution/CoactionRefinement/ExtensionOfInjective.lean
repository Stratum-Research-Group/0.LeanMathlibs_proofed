import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.HomogeneousBasicOpens
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ExtensionOfInjective

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ext_of_injective {R L : CommRingCat.{u}} (h : R ⟶ L) (hinj : Function.Injective h.hom)
    {Y Z : Scheme.{u}} {f g : Spec R ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] (hs : f ≫ s = g ≫ s)
    (hU : Spec.map h ≫ f = Spec.map h ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let U' : Over Z := Over.mk (Spec.map h ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g hs.symm
  let ι' : U' ⟶ X' := Over.homMk (Spec.map h)
  have : IsSeparated Y'.hom := ‹_›
  have hι : ι' ≫ f' = ι' ≫ g' := by ext1; exact hU
  have hc : (equalizer.lift ι' hι).left ≫ (equalizer.ι f' g').left = Spec.map h := by
    rw [← Over.comp_left, equalizer.lift_ι]
    rfl
  have : IsAffine X'.left := inferInstanceAs (IsAffine (Spec R))
  obtain ⟨hA, hsurj⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine (equalizer.ι f' g').left
  have h1 : Function.Injective (Spec.map h).appTop := by
    have H : ∀ x, (Scheme.ΓSpecIso L).hom ((Spec.map h).appTop x) = h ((Scheme.ΓSpecIso R).hom x) :=
      fun x => by rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
    intro a b hab
    have hab' := congrArg (Scheme.ΓSpecIso L).hom hab
    rw [H, H] at hab'
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1 (hinj hab')
  have h2 : Function.Injective (equalizer.ι f' g').left.appTop := by
    rw [← hc, Scheme.Hom.comp_appTop] at h1
    exact Function.Injective.of_comp h1
  have : IsIso (equalizer.ι f' g').left.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).2 ⟨h2, hsurj⟩
  have : IsIso (equalizer.ι f' g').left := by
    have : IsIso ((equalizer.ι f' g').left ≫ X'.left.isoSpec.hom) := by
      rw [← Scheme.isoSpec_hom_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right _ X'.left.isoSpec.hom
  rw [← cancel_epi (equalizer.ι f' g').left]
  exact congr($(equalizer.condition f' g').left)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionRefinement.ExtensionOfInjective
