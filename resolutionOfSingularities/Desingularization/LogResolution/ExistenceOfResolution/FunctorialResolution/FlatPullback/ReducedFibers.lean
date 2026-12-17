import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.SmoothReduced
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ReducedFibers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

attribute [local instance] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.flat_fromSpecStalk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isIso_stalkMap_of_flat_of_preimmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g] [IsPreimmersion g] (x : X) :
    IsIso (g.stalkMap x) := by
  have hflat : (g.stalkMap x).hom.Flat := Flat.stalkMap g x
  have hsurj := g.stalkMap_surjective x
  let _ := (g.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := hflat
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj := FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isIso_stalkMap_pullback_fromSpecStalk (X Z : Scheme.{u}) (f : Z ⟶ X) (x : X) (z : (pullback f (X.fromSpecStalk x) : Scheme.{u})) :
    IsIso ((pullback.fst f (X.fromSpecStalk x)).stalkMap z) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isIso_stalkMap_of_flat_of_preimmersion (pullback.fst f (Scheme.fromSpecStalk _ x)) z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isReduced_of_isIso_stalkMap {X Z : Scheme.{u}} (g : X ⟶ Z) [IsReduced Z]
    (h : ∀ z : X, IsIso (g.stalkMap z)) : IsReduced X := by
  have : ∀ z : X, _root_.IsReduced (X.presheaf.stalk z) := fun z => by
    have := h z
    let eq := (asIso (g.stalkMap z)).commRingCatIsoToRingEquiv
    exact isReduced_of_injective eq.symm.toRingHom eq.symm.injective
  exact isReduced_of_isReduced_stalk X

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.fiber_reduced_of_smooth_over_spec_stalk : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberReducedOfSmoothBaseChangeSpecStalk.{u} := by
  intro W Y Y' c _ e x y
  have sq1 := (IsPullback.of_hasPullback e (Y'.fromSpecStalk x))
  have sqF := (IsPullback.of_hasPullback (pullback.fst e (Y'.fromSpecStalk x) ≫ c) (Y.fromSpecResidueField y)).flip
  have sqG := (IsPullback.of_hasPullback c (Y.fromSpecResidueField y)).flip
  have H1 := IsPullback.of_right' sqF sqG
  have H := H1.paste_vert sq1
  have : Smooth (pullback.snd c (Y.fromSpecResidueField y)) := inferInstance
  have hG : IsReduced (pullback c (Y.fromSpecResidueField y)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced' _ _ (pullback.snd c (Y.fromSpecResidueField y))
  have hQ : IsReduced (pullback (pullback.fst c (Y.fromSpecResidueField y) ≫ e) (Y'.fromSpecStalk x)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isReduced_of_isIso_stalkMap (pullback.fst _ (Y'.fromSpecStalk x))
      (fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.isIso_stalkMap_pullback_fromSpecStalk _ _ _ x z)
  have hO : IsOpenImmersion H.isoPullback.hom := IsOpenImmersion.of_isIso _
  exact @isReduced_of_isOpenImmersion _ _ H.isoPullback.hom hO hQ

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ReducedFibers
