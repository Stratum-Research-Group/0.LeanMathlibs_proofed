import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.LocalWeightMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.PushoutSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.TwistedRingMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite LaurentPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit {R : Type*} [CommRing R] (m : ℤ) : (LaurentPolynomial R)ˣ :=
  ⟨T m, T (-m), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit_zpow {R : Type*} [CommRing R] (m b : ℤ) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit (R := R) m ^ b : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = T (m * b) := by
  have key : ∀ b : ℤ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit (R := R) m ^ b = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit (m * b) := by
    intro b
    induction b using Int.induction_on with
    | zero => apply Units.ext; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit, T_zero]
    | succ n ih =>
      rw [zpow_add_one, ih]; apply Units.ext
      change (T (m * n) : LaurentPolynomial R) * T m = T (m * (n + 1))
      rw [← T_add]; congr 1; ring
    | pred n ih =>
      rw [zpow_sub_one, ih]; apply Units.ext
      change (T (m * -n) : LaurentPolynomial R) * T (-m) = T (m * (-n - 1))
      rw [← T_add]; congr 1; ring
  rw [key]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.val_units_map_zpow {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Rˣ) (b : ℤ) :
    f ((v ^ b : Rˣ) : R) = ((Units.map f.toMonoidHom v ^ b : Sˣ) : S) := by
  rw [← map_zpow]; rfl

section
variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (A : E.EE.affineOpens)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage : Γ(Er.EE, ⊤) →+* Γ(Er.EE, q ⁻¹ᵁ A.1) :=
  (Er.EE.presheaf.map (homOfLE le_top).op).hom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit : Γ(Er.EE, q ⁻¹ᵁ A.1)ˣ := Units.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A).toMonoidHom Er.w_unit.unit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage_wUnit_zpow (b : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A ((Er.w_unit.unit ^ b : Γ(Er.EE, ⊤)ˣ) : Γ(Er.EE, ⊤)) =
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit Er q A ^ b : Γ(Er.EE, q ⁻¹ᵁ A.1)ˣ) : Γ(Er.EE, q ⁻¹ᵁ A.1)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.val_units_map_zpow _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit_val : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit Er q A : Γ(Er.EE, q ⁻¹ᵁ A.1)ˣ) : Γ(Er.EE, q ⁻¹ᵁ A.1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.w := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p →+* LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ A.1) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift ((C : Γ(Er.EE, q ⁻¹ᵁ A.1) →+* _).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A).comp
      ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv ≫ Er.s.appTop).hom))
    (T 1 * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T'))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.laurentUnit (-(Er.r0 : ℤ)) * Units.map (C : Γ(Er.EE, q ⁻¹ᵁ A.1) →+* _).toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit Er q A))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.map_restrict_refl (y : Γ(Er.EE, q ⁻¹ᵁ A.1)) : Er.EE.presheaf.map (homOfLE (le_refl (q ⁻¹ᵁ A.1))).op y = y := by
  show (Er.EE.presheaf.map (𝟙 _)) y = y
  rw [CategoryTheory.Functor.map_id]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.app_restrict_top (x : Γ(E.EE, ⊤)) :
    q.app A.1 (E.EE.presheaf.map (homOfLE le_top).op x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A (q.appTop x) := by
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.app_restrict_top q (le_refl (q ⁻¹ᵁ A.1)) x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.map_restrict_refl] at e
  exact e

end

section
variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
  {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coordinateMap_app_top_X (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv Polynomial.X) = E.T := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_toSpecΓ_comp_spec_map]
  simp [Polynomial.eval₂_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.rootingMap_app_top_X (r0 : ℕ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p r0).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv Polynomial.X) =
      (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))).inv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0 ^ r0 * MvPolynomial.X 1)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSections_spec_map_specGlobalSectionsIso_inv]
  simp [Polynomial.eval₂_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_square_comm (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E).appTop ≫ E.EE.presheaf.map (homOfLE le_top).op) ≫
        CommRingCat.ofHom ((C : Γ(Er.EE, q ⁻¹ᵁ A.1) →+* _).comp (q.app A.1).hom) =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0).appTop ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap Er q A) := by
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv]
  ext1
  apply Polynomial.ringHom_ext'
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext _ _
  · have hqT : q.appTop E.T = Er.T' ^ Er.r0 * Er.w := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E Er q t h.1]; rfl
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coordinateMap_app_top_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.app_restrict_top, hqT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.rootingMap_app_top_X, Iso.inv_hom_id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap, map_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p), map_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p),
      map_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift _ _ _), map_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift _ _ _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X]
    have hTT : (T (Er.r0 : ℤ) : LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ A.1)) * T (-(Er.r0 : ℤ)) = 1 := by
      rw [← T_add, add_neg_cancel, T_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit_val, map_mul, map_pow, mul_pow, T_pow, mul_one]
    change C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T') ^ Er.r0 * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.w) =
      T (Er.r0 : ℤ) * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T') ^ Er.r0 * (T (-(Er.r0 : ℤ)) * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.w))
    linear_combination (-(C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T') ^ Er.r0 * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.w))) * hTT

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) :
    Γ(Er.EE, q ⁻¹ᵁ A.1) →+* LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ A.1) :=
  ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).desc (CommRingCat.ofHom ((C : Γ(Er.EE, q ⁻¹ᵁ A.1) →+* _).comp (q.app A.1).hom))
    ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap Er q A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_square_comm h A)).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_pullback_eq_C (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) (g : Γ(E.EE, A.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (q.app A.1 g) = C (q.app A.1 g) := by
  have e := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).inl_desc (CommRingCat.ofHom ((C : Γ(Er.EE, q ⁻¹ᵁ A.1) →+* _).comp (q.app A.1).hom))
    ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap Er q A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_square_comm h A)
  exact congrArg (fun f => f.hom g) e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_twistedPullback (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) (y : Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)), ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A (t.appTop y)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap Er q A ((Scheme.ΓSpecIso _).hom y) := by
  have e := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.isPushout_sections h A).inr_desc (CommRingCat.ofHom ((C : Γ(Er.EE, q ⁻¹ᵁ A.1) →+* _).comp (q.app A.1).hom))
    ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap Er q A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_square_comm h A)
  exact congrArg (fun f => f.hom y) e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_rootCoordinate (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T') = T 1 * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.T') := by
  conv_lhs => rw [h.1.2.1]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_twistedPullback, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, Iso.inv_hom_id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_wUnit (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t) (A : E.EE.affineOpens) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction h A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.w) = T (-(Er.r0 : ℤ)) * C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictToPreimage Er q A Er.w) := by
  conv_lhs => rw [h.1.2.2.1]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.coaction_twistedPullback, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord, Iso.inv_hom_id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.twistedRingMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X]
  simp only [Matrix.cons_val_one, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.restrictedWUnit_val]
  rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.TwistedRingMap
