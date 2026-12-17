import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.ringHom_ext_primeField (p : ℕ) {R : Type*} [Semiring R] (f g : ULift.{u} (ZMod p) →+* R) :
    f = g := by
  have : f.comp ULift.ringEquiv.symm.toRingHom = g.comp ULift.ringEquiv.symm.toRingHom :=
    Subsingleton.elim _ _
  ext x
  have h := congrArg (fun h => h (ULift.ringEquiv x)) this
  simpa using h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.hom_to_spec_primeField_ext (p : ℕ) {X : Scheme.{u}} (f g : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod p)))) :
    f = g := by
  apply ext_of_isAffine
  have h : (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} (ZMod p)))).inv ≫ f.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} (ZMod p)))).inv ≫ g.appTop := by
    ext1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.ringHom_ext_primeField p _ _
  exact (cancel_epi _).mp h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom (p : ℕ) {R : Type u} [CommRing R] (h : ((p : ℕ) : R) = 0) :
    ULift.{u} (ZMod p) →+* R :=
  (ZMod.castHom (ringChar.dvd h) R).comp ULift.ringEquiv.toRingHom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField (p : ℕ) (X : Scheme.{u}) (h : ((p : ℕ) : Γ(X, ⊤)) = 0) :
    X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod p))) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.primeFieldHom p h))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt (p : ℕ) : Spec (CommRingCat.of (ULift.{u} (ZMod p))) ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u} :=
  Spec.map (CommRingCat.ofHom ((Int.castRingHom (ULift.{u} (ZMod p))).comp ULift.ringEquiv.toRingHom))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.hom_to_spec_int_ext {X : Scheme.{u}} (f g : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) : f = g :=
  specULiftZIsTerminal.hom_ext _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (m : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) [IsSeparated m]
    [LocallyOfFiniteType m] [QuasiCompact m] [IsReduced X] (h : ((p : ℕ) : Γ(X, ⊤)) = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (ULift.{u} (ZMod p)) where
  X := X
  s := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField p X h
  reduced := inferInstance
  separated := by
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField p X h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p = m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.hom_to_spec_int_ext _ _
    have : IsSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField p X h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p) := e ▸ inferInstance
    exact IsSeparated.of_comp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p)
  lft := by
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField p X h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p = m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.hom_to_spec_int_ext _ _
    have : LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField p X h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p) := e ▸ inferInstance
    exact locallyOfFiniteType_of_comp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p)
  qc := by
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField p X h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p = m := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.hom_to_spec_int_ext _ _
    have : QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.toSpecPrimeField p X h ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p) := e ▸ inferInstance
    exact QuasiCompact.of_comp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.specPrimeFieldToSpecInt p)

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField_scheme (p : ℕ) [Fact p.Prime] (X : Scheme.{u}) (m : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) [IsSeparated m]
    [LocallyOfFiniteType m] [QuasiCompact m] [IsReduced X] (h : ((p : ℕ) : Γ(X, ⊤)) = 0) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p X m h).X = X := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.natCast_eq_zero_of_vertical (X : Scheme.{u}) (p : ℕ) (h : ∀ x : X, x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p) :
    ((p : ℕ) : Γ(X, ⊤)) = 0 := by
  have key : ∀ x : X, X.presheaf.germ ⊤ x trivial ((p : ℕ) : Γ(X, ⊤)) =
      X.presheaf.germ ⊤ x trivial 0 := by
    intro x
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.natCast_stalk_eq_germ, map_zero]
    exact h x
  exact TopCat.Presheaf.section_ext X.sheaf ⊤ _ _ (fun x _ => key x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_of_map {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) (x : X)
    (h : f x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime Y p) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p := by
  have := congrArg (f.stalkMap x).hom h
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime, Set.mem_ofPred_eq] at this ⊢
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.quasiCompact_of_noetherianSpace {X Y : Scheme.{u}} (f : X ⟶ Y) [NoetherianSpace X] :
    QuasiCompact f :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun _ _ => NoetherianSpace.isCompact _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
