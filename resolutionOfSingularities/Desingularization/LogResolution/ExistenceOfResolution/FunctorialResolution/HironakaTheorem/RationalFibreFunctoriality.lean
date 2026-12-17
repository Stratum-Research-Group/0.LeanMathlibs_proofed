import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RelativeDimension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.LocalSequences
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximalGeneralizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.SmoothHomComposition
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverIntSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibreFunctoriality
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.toSpecRat_unique {T : Scheme.{u}} (a b : T ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u}) : a = b :=
  (cancel_mono (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})).1 (specULiftZIsTerminal.hom_ext _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.flat_of_comp_of_isPreimmersion {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [Flat g] [IsPreimmersion g]
    [Flat (f ≫ g)] : Flat f := by
  refine Flat.of_stalkMap f fun x => ?_
  have h1 := Flat.stalkMap (f ≫ g) x
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_stalkMap_of_flat_of_isPreimmersion g (f x)
  have h2 : (g.stalkMap (f x) ≫ f.stalkMap x).hom.Flat := Scheme.Hom.stalkMap_comp f g x ▸ h1
  rw [CommRingCat.hom_comp] at h2
  exact (RingHom.Flat.comp_iff_of_bijective_right
    ((ConcreteCategory.isIso_iff_bijective _).mp this)).mp h2

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.isPreimmersion_toRat {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) : IsPreimmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme s) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme
  infer_instance

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.flat_pullback_fst_fromSpecStalk {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) :
    Flat (pullback.fst ((R.T V).p j) (V.X.fromSpecStalk ξ)) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_fromSpecStalk V.X ξ
  exact MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback _ _).flip inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.flat_localToRationalFiber {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) (ξ : V.X) (h : CharZero (V.X.residueField ξ)) :
    Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h) := by
  have : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V)) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber_comp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.flat_pullback_fst_fromSpecStalk R V ξ
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.flat_of_comp_of_isPreimmersion _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V))

end

variable {j : ℕ} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerRule.{u} j)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom {V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V :=
  pullback.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}) (R.map a j) (𝟙 _) (𝟙 _)
    (specULiftZIsTerminal.hom_ext _ _) (by simp)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom_comp {V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) = _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y) ≫ R.map a j :=
  pullback.lift_fst _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullback_rationalFiberHom {V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) :
    IsPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V)) (R.map a j) := by
  refine IsPullback.of_right (h₁₂ := pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})) (v₁₃ := Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})
    (h₂₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom_comp R a) (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})).flip
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a ≫ pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}) = pullback.snd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u}) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have e2 : R.map a j ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y := specULiftZIsTerminal.hom_ext _ _
  rw [e1, e2]
  exact (IsPullback.of_hasPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y) (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})).flip

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullback_rationalFiberHom_base {V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) :
    IsPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y) ≫ (R.T Y).p j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) ≫ (R.T V).p j) a.f :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullback_rationalFiberHom R a).paste_vert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularOfSmooth.towerMap_isPullback_unique R a j).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.charZero_residueField_of_map {V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (y : Y.X) (hV : CharZero (V.X.residueField (a.f y))) :
    CharZero (Y.X.residueField y) :=
  (RingHom.charZero_iff (a.f.residueFieldMap y).hom.injective).mp hV

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isLocallyNoetherian_rationalFiber (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}) : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R V) :=
  LocallyOfFiniteType.isLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberMap R V)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.exists_smooth_open_of_relative_dimension {V Y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVariety.{u}} (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntVarietySmoothHom Y V) (y : Y.X) (ξ : V.X) (ha : a.f y = ξ)
    (hV : CharZero (V.X.residueField ξ)) (hY : CharZero (Y.X.residueField y)) :
    ∃ (U : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R Y).Opens) (n : ℕ) (κ : R.localScheme Y y ⟶ U), QuasiCompact U.ι ∧
      SmoothOfRelativeDimension n (U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a) ∧ Flat κ ∧ κ ≫ U.ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hY ∧
      κ ≫ U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a = R.localSchemeMapOfEq a y ξ ha ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R V ξ hV := by
  have := a.smooth
  obtain ⟨U', n, hyU, hsm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.smooth_locally_of_relative_dimension a.f y
  set c := _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R Y) ≫ (R.T Y).p j with hc
  let U : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R Y).Opens := c ⁻¹ᵁ U'
  have sq : IsPullback (c ∣_ U') (U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a) (U'.ι ≫ a.f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiberToScheme (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.towerStructureMap R V) ≫ (R.T V).p j) :=
    (isPullback_morphismRestrict c U').paste_vert (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullback_rationalFiberHom_base R a).flip
  have hsmU : SmoothOfRelativeDimension n (U.ι ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom R a) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange n
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) sq hsm
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hY ≫ c = pullback.snd _ _ ≫ Y.X.fromSpecStalk y := by
    rw [hc, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber_comp]
    exact pullback.condition
  have hrange : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hY).base ⊆ Set.range U.ι.base := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    show c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hY z) ∈ U'
    have hz : c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hY z) =
        Y.X.fromSpecStalk y (pullback.snd ((R.T Y).p j) (Y.X.fromSpecStalk y) z) := by
      rw [← Scheme.Hom.comp_apply, e]
      rfl
    rw [hz]
    have hm : Y.X.fromSpecStalk y (pullback.snd ((R.T Y).p j) (Y.X.fromSpecStalk y) z) ∈
        Set.range (Y.X.fromSpecStalk y) := ⟨_, rfl⟩
    have hsp : Y.X.fromSpecStalk y (pullback.snd ((R.T Y).p j) (Y.X.fromSpecStalk y) z) ⤳ y := by
      have h := Scheme.range_fromSpecStalk (X := Y.X) (x := y)
      rw [h] at hm
      exact hm
    exact hsp.mem_open U'.isOpen hyU
  let κ := IsOpenImmersion.lift U.ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hY) hrange
  have hκ : κ ≫ U.ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber R Y y hY := IsOpenImmersion.lift_fac _ _ _
  have : IsLocallyNoetherian (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiber R Y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isLocallyNoetherian_rationalFiber R Y
  refine ⟨U, n, κ, inferInstance, hsmU, ?_, hκ, ?_⟩
  · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.flat_localToRationalFiber R Y y hY
    have : Flat (κ ≫ U.ι) := by rw [hκ]; exact this
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.flat_of_comp_of_isPreimmersion κ U.ι
  · rw [← Category.assoc, hκ]
    subst ha
    apply pullback.hom_ext
    · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.rationalFiberHom_comp, ← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber_comp, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.localToRationalFiber_comp]
      exact (pullback.lift_fst _ _ _).symm
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.Functoriality.toSpecRat_unique _ _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.RationalFibreFunctoriality
