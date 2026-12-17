import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusLocalizations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusScheme
open CategoryTheory AlgebraicGeometry

universe u

section

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme : Scheme.{u} := Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R :=
  Spec.map (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p (R + 1) :=
  Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus.{u} p R))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R))).inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable p R)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinateInv : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R))).inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariableInv p R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate_mul_inv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate.{u} p R * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinateInv p R = 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinateInv, ← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable_mul_inv, map_one]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isOpenImmersion_unitLocusToExtendedNode : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode.{u} p R) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isOpenImmersion_spec_extendedNodeToUnitLocus p R

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instSmoothOfRelativeDimensionOneUnitLocusProjection : SmoothOfRelativeDimension 1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection.{u} p R) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) 1).mpr
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.instIsStandardSmoothOfRelativeDimensionOne p R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.surjective_unitLocusProjection : Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection.{u} p R) := by
  let s : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R := Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusSection.{u} p R))
  have h0 : (CommRingCat.ofHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R)) ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusSection.{u} p R)) =
      𝟙 (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) := by
    apply CommRingCat.hom_ext
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusSection_comp_algebraMap p R
  have h : s ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R = 𝟙 _ := by
    simp only [s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection]
    exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map h0).trans (Spec.map_id _))
  refine ⟨fun x => ⟨s x, ?_⟩⟩
  rw [← Scheme.Hom.comp_apply, h]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.spec_map_globalSections_inv {A B : CommRingCat.{u}} (f : A ⟶ B) (r : A) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso A).inv r) = (Scheme.ΓSpecIso B).inv (f r) := by
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode_coord_zero : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode.{u} p R).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord]
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.spec_map_globalSections_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.spec_map_globalSections_inv]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate, ← map_mul]
  congr 1
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus_generator p R (Sum.inr 0)).trans rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode_coord_one : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode.{u} p R).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p (R + 1) 1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinateInv p R * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToExtendedNode, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord]
  erw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.spec_map_globalSections_inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.spec_map_globalSections_inv]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinateInv, ← map_mul]
  congr 1
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus_generator p R (Sum.inr 1)).trans rfl

section

variable (A : Type u) [CommRing A]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSectionsHom {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) : A →+* Γ(Y, ⊤) :=
  h.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.toSpecΓ_globalSectionsHom {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) :
    Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSectionsHom A h)) = h := by
  have e1 : CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSectionsHom A h) = (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ h.appTop := rfl
  rw [e1, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) (w : Γ(Y, ⊤)) (hw : IsUnit w) :
    Localization.Away (Polynomial.X : Polynomial A) →+* Γ(Y, ⊤) :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial A)
    (g := Polynomial.eval₂RingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSectionsHom A h) w) (by simpa using hw)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) (w : Γ(Y, ⊤)) (hw : IsUnit w) :
    Y ⟶ Spec (CommRingCat.of (Localization.Away (Polynomial.X : Polynomial A))) :=
  Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval A h w hw))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval_comp_algebraMap {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) (w : Γ(Y, ⊤)) (hw : IsUnit w) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval A h w hw).comp (algebraMap A (Localization.Away (Polynomial.X : Polynomial A))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.globalSectionsHom A h := by
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A (Polynomial A)
    (Localization.Away (Polynomial.X : Polynomial A)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval, IsLocalization.Away.lift_eq]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift_comp_spec_algebraMap {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) (w : Γ(Y, ⊤)) (hw : IsUnit w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift A h w hw ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (Polynomial.X : Polynomial A)))) =
      h := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval_comp_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.toSpecΓ_globalSectionsHom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift_variable {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) (w : Γ(Y, ⊤)) (hw : IsUnit w) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift A h w hw).appTop ((Scheme.ΓSpecIso _).inv
      (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A)) Polynomial.X)) = w := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.spec_map_globalSections_inv, Scheme.toSpecΓ_appTop,
    Iso.inv_hom_id_apply]
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval A h w hw _ = w
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialEval, IsLocalization.Away.lift_eq]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomial_hom_ext {Y : Scheme.{u}} (m m' : Y ⟶ Spec (CommRingCat.of (Localization.Away (Polynomial.X : Polynomial A))))
    (h1 : m ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (Polynomial.X : Polynomial A)))) =
      m' ≫ Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (Polynomial.X : Polynomial A)))))
    (h2 : m.appTop ((Scheme.ΓSpecIso _).inv
      (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A)) Polynomial.X)) =
      m'.appTop ((Scheme.ΓSpecIso _).inv
      (algebraMap (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A)) Polynomial.X))) : m = m' := by
  have hμ : m.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of _)).inv.hom =
      m'.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away (Polynomial.X : Polynomial A)))).inv.hom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
    apply Polynomial.ringHom_ext
    · intro a
      have := congrArg (fun f => Scheme.Hom.appTop f ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) h1
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.spec_map_globalSections_inv] at this
      simp only [RingHom.comp_apply]
      rw [show (Polynomial.C a) = algebraMap A (Polynomial A) a by rw [Polynomial.algebraMap_eq],
        ← IsScalarTower.algebraMap_apply A (Polynomial A) (Localization.Away (Polynomial.X : Polynomial A))]
      exact this
    · exact h2
  exact ext_to_Spec (CommRingCat.hom_ext hμ)

end

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift {Y : Scheme.{u}} (h : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) (w : Γ(Y, ⊤)) (hw : IsUnit w) : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) h w hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift_projection {Y : Scheme.{u}} (h : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) (w : Γ(Y, ⊤)) (hw : IsUnit w) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift p R h w hw ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R = h :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift_comp_spec_algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) h w hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift_unitCoordinate {Y : Scheme.{u}} (h : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R) (w : Γ(Y, ⊤)) (hw : IsUnit w) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusLift p R h w hw).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R) = w :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomialLift_variable (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) h w hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme_hom_ext {Y : Scheme.{u}} (m m' : Y ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusScheme.{u} p R) (h1 : m ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R = m' ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection p R)
    (h2 : m.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R) = m'.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitCoordinate p R)) : m = m' :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedPolynomial_hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) m m' h1 h2

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.smooth_unitLocusProjection : Smooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusProjection.{u} p R) := SmoothOfRelativeDimension.smooth 1 _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusScheme
