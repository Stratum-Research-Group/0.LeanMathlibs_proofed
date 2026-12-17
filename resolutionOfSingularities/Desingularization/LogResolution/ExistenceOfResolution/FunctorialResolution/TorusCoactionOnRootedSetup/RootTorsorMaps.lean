import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.PullbackLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.SpecLaurentSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.RootTorsorMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.unitOfMulEqOne {R : Type u} [CommRing R] (a b : R) (hab : a * b = 1) : Γ(Spec (CommRingCat.of R), ⊤)ˣ :=
  ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv a, (Scheme.ΓSpecIso (CommRingCat.of R)).inv b,
    by rw [← map_mul, hab, map_one], by rw [← map_mul, mul_comm, hab, map_one]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.laurent_T_neg_mul_T {R : Type u} [CommRing R] (r : ℕ) :
    (LaurentPolynomial.T (-(r : ℤ)) : LaurentPolynomial R) * LaurentPolynomial.T r = 1 := by
  rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) {W : Er.EE.Opens}
    (hA : IsAffineOpen W) :
    Spec (CommRingCat.of (LaurentPolynomial Γ(Er.EE, W))) ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.globalSectionsHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA ≫ t)).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)))
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.T' * (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T 1))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA) Er.w_unit.unit * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.unitOfMulEqOne (LaurentPolynomial.T (-(Er.r0 : ℤ))) (LaurentPolynomial.T Er.r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.laurent_T_neg_mul_T _))

section
variable {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} {W : Er.EE.Opens}
  (hA : IsAffineOpen W)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_coord_zero : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap Er t hA).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0) =
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.T' * (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T 1) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_rootCoord _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_coord_one : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap Er t hA).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1) =
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.w * (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T (-(Er.r0 : ℤ))) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorMorphism_unitCoord, Units.val_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.unitsPullback_val]; rfl

end

section
variable {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ E.EE}
  {t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t) {W : Er.EE.Opens} (hA : IsAffineOpen W)
include h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_condition : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA ≫ q) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap Er t hA ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0 := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.affineLine_hom_ext
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.paramToAffineLine_globalSections_affineLineCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_globalSections_affineLineCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_coord_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_coord_one, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.param_eq_of_isRootTorsorOf h, ← h.2.1, ← h.2.2.1,
    map_mul, map_pow]
  have hτσ : (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial Γ(Er.EE, W)))).inv (LaurentPolynomial.T 1) ^ Er.r0 *
      (Scheme.ΓSpecIso _).inv (LaurentPolynomial.T (-(Er.r0 : ℤ))) = 1 := by
    rw [← map_pow, ← map_mul, LaurentPolynomial.T_pow, mul_one, mul_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.laurent_T_neg_mul_T, map_one]
  linear_combination (-((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.T' ^ Er.r0 * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA).appTop Er.w)) * hτσ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap : Spec (CommRingCat.of (LaurentPolynomial Γ(Er.EE, W))) ⟶ Er.EE :=
  h.1.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA ≫ q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap Er t hA) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap_condition h hA)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_comp_projection : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap h hA ≫ q = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA ≫ q := h.1.lift_fst _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_comp_param : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap h hA ≫ t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.rootTorsorMap Er t hA := h.1.lift_snd _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_preimage {U0 : E.EE.Opens} (hA : IsAffineOpen (q ⁻¹ᵁ U0)) :
    (⊤ : (Spec (CommRingCat.of (LaurentPolynomial Γ(Er.EE, q ⁻¹ᵁ U0)))).Opens) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap h hA ⁻¹ᵁ (q ⁻¹ᵁ U0) := by
  intro x _
  show q (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap h hA x) ∈ U0
  rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.torusActionMap_comp_projection, Scheme.Hom.comp_apply]
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.specLaurentToScheme hA x ∈ Set.range hA.fromSpec := ⟨_, rfl⟩
  rw [hA.range_fromSpec] at hx
  exact hx

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusCoactionOnRootedSetup.RootTorsorMaps
