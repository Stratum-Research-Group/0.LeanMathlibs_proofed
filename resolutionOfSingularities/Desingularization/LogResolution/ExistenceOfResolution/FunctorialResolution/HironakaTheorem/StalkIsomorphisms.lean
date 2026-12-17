import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.StalkIsomorphisms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.StalkIsomorphisms.isIso_stalkMap_of_flat_of_isPreimmersion {X Y : Scheme.{u}} (j : X ⟶ Y) [Flat j] [IsPreimmersion j] (x : X) :
    IsIso (j.stalkMap x) := by
  have hs : Function.Surjective (j.stalkMap x) := j.stalkMap_surjective x
  have hf : (j.stalkMap x).hom.Flat := Flat.stalkMap j x
  let _ := (j.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) := hf
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (j.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (j x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hi : Function.Injective (j.stalkMap x) :=
    FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (j x)) (X.presheaf.stalk x)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hi, hs⟩

end

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPreimmersion_toRat {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) : IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme s) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsPreimmersion)
    (IsPullback.of_hasPullback _ _).flip inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_of_comp_of_isPreimmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat g] [IsPreimmersion g]
    [Flat (f ≫ g)] : Flat f := by
  refine Flat.of_stalkMap f fun x => ?_
  have h1 := Flat.stalkMap (f ≫ g) x
  rw [Scheme.Hom.stalkMap_comp] at h1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.StalkIsomorphisms.isIso_stalkMap_of_flat_of_isPreimmersion g (f x)
  have he : f.stalkMap x = inv (g.stalkMap (f x)) ≫ (g.stalkMap (f x) ≫ f.stalkMap x) := by
    rw [IsIso.inv_hom_id_assoc]
  rw [he, CommRingCat.hom_comp]
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (inv (g.stalkMap (f x))))) h1

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_pullback_fst_fromSpecStalk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) :
    Flat (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.flat_fromSpecStalk V.X ξ
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback _ _).flip inferInstance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPreimmersion_pullback_fst_fromSpecStalk (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) :
    IsPreimmersion (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsPreimmersion)
    (IsPullback.of_hasPullback _ _).flip inferInstance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_localToRationalFiber (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h) := by
  have : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V)) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber_comp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_pullback_fst_fromSpecStalk R V ξ
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_of_comp_of_isPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPreimmersion_localToRationalFiber (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) :
    IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h) := by
  have : IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber_comp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPreimmersion_pullback_fst_fromSpecStalk R V ξ
  exact IsPreimmersion.of_comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.flat_localToAmbient (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient_eq R V ξ h]; infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPreimmersion_localToAmbient (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) :
    IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient R V ξ) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToAmbient_eq R V ξ h]; infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.StalkIsomorphisms
