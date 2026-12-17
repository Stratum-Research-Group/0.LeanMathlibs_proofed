import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.TorsorRingLifts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

open LaurentPolynomial

variable (p : ℕ) [Fact p.Prime] (r0 : ℕ)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p :=
  Polynomial.eval₂RingHom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0 ^ r0 * MvPolynomial.X 1))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_eq_spec : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap.{u} p r0 = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom p r0)) := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation : Polynomial (LaurentPolynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) :=
  Polynomial.X ^ r0 - Polynomial.C (LaurentPolynomial.C Polynomial.X * T 1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_inv_mul_unit : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X 2) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1) = 1 := by
  rw [mul_comm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_unit_mul_inv]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing : LaurentPolynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
    (g := Polynomial.eval₂RingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom p r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2)))
    (by rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]; exact ⟨⟨_, _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_inv_mul_unit p, by rw [mul_comm]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_inv_mul_unit p⟩, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_C (a : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing p r0 (LaurentPolynomial.C a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom p r0 a := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing, ← Polynomial.toLaurent_C, ← algebraMap_eq_toLaurent, IsLocalization.Away.lift_eq,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_T_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing p r0 (T 1 : LaurentPolynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing, ← Polynomial.toLaurent_X, ← algebraMap_eq_toLaurent, IsLocalization.Away.lift_eq,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_T_neg_one : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing p r0 (T (-1) : LaurentPolynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1) := by
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing p r0 (T (-1)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2) = 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_T_one, ← map_mul, ← T_add]; norm_num [T_zero]
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing p r0 (T (-1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing p r0 (T (-1)) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 2) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1)) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_inv_mul_unit, mul_one]
    _ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1) := by rw [← mul_assoc, h, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom_X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom.{u} p r0 Polynomial.X = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0) ^ r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 1) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_mul, map_pow]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing : AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p :=
  AdjoinRoot.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing p r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk p (MvPolynomial.X 0)) (by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_T_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom_X,
      mul_assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootTorsorMk_unit_mul_inv, mul_one, sub_self])

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootUnit : (AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0))ˣ :=
  ⟨AdjoinRoot.of _ (T (-1)), AdjoinRoot.of _ (T 1), by rw [← map_mul, ← T_add]; norm_num [T_zero],
    by rw [← map_mul, ← T_add]; norm_num [T_zero]⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p →+* AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) _) (AdjoinRoot.root _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootUnit p r0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRing_round_trip : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0) = RingHom.id _ := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRing_ringHom_ext
  · rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing, AdjoinRoot.lift_root]
  · rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, RingHom.id_apply]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootUnit, Units.val_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing, AdjoinRoot.lift_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_T_neg_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_pow_eq : AdjoinRoot.root (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0) ^ r0 =
    AdjoinRoot.of _ (LaurentPolynomial.C Polynomial.X * T 1) := by
  have h := AdjoinRoot.eval₂_root (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot_X (i : Fin 3) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p (MvPolynomial.X i)) =
    ![AdjoinRoot.root _, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootUnit p r0 : (AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0))ˣ) : AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0)),
      (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootUnit p r0)⁻¹ : (AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0))ˣ) : AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0))] i :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingLift_X _ _ _ i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRoot_round_trip_of : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0)).comp (AdjoinRoot.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0)) = AdjoinRoot.of _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))))
  apply Polynomial.ringHom_ext
  · intro a
    have : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0)).comp (AdjoinRoot.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0))).comp LaurentPolynomial.C =
        (AdjoinRoot.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0)).comp LaurentPolynomial.C := by
      apply Polynomial.ringHom_ext
      · intro c
        exact DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0)).comp (AdjoinRoot.of _)).comp
          (LaurentPolynomial.C.comp Polynomial.C)) ((AdjoinRoot.of _).comp (LaurentPolynomial.C.comp Polynomial.C))) c
      · simp only [RingHom.comp_apply]
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing, AdjoinRoot.lift_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom_X, map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot_X]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.root_pow_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootUnit, Units.val_mk, ← map_mul, mul_assoc, ← T_add]
        norm_num [T_zero]
    have h2 := DFunLike.congr_fun this a
    simp only [RingHom.comp_apply] at h2 ⊢
    rw [algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    exact h2
  · simp only [RingHom.comp_apply]
    rw [algebraMap_eq_toLaurent, Polynomial.toLaurent_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing, AdjoinRoot.lift_of, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_T_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot_X]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootUnit]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRoot_round_trip : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro s
    exact DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRoot_round_trip_of p r0) s
  · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0 (AdjoinRoot.root _)) = AdjoinRoot.root _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing, AdjoinRoot.lift_root, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot_X]
    rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootEquivTorsorRing : AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0) ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p :=
  RingEquiv.ofRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRingToAdjoinRoot p r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.torsorRing_round_trip p r0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRoot_round_trip p r0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom_eq_comp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom.{u} p r0 = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0).comp (algebraMap (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0))) := by
  apply Polynomial.ringHom_ext
  · intro c
    exact DFunLike.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.localizationInt_ringHom_ext ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom p r0).comp Polynomial.C)
      (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing p r0).comp (algebraMap _ (AdjoinRoot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0)))).comp Polynomial.C)) c
  · rw [RingHom.comp_apply, AdjoinRoot.algebraMap_eq', RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootToTorsorRing, AdjoinRoot.lift_of,
      LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.laurentToTorsorRing_C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.faithfullyFlat_rootPowerHom (h : 1 ≤ r0) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom.{u} p r0).FaithfullyFlat := by
  have : Nontrivial (LaurentPolynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) :=
    (AddMonoidAlgebra.basis ℤ (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).repr.toEquiv.nontrivial
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerHom_eq_comp, IsScalarTower.algebraMap_eq (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (LaurentPolynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))]
  refine RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.FaithfullyFlat.stableUnderComposition _ _ ?_ ?_) (RingHom.FaithfullyFlat.of_bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.adjoinRootEquivTorsorRing p r0).bijective)
  · refine RingHom.faithfullyFlat_algebraMap_iff.mpr ?_
    have := Module.FaithfullyFlat.finsupp (R := Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) ℤ
    exact Module.FaithfullyFlat.of_linearEquiv (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (ℤ →₀ Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))
      (AddMonoidAlgebra.basis ℤ (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).repr
  · refine RingHom.faithfullyFlat_algebraMap_iff.mpr ?_
    have hm : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0).Monic := Polynomial.monic_X_pow_sub_C _ (by omega)
    have hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0).natDegree = r0 := Polynomial.natDegree_X_pow_sub_C _
    have : Nonempty (Fin (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0).natDegree) := ⟨⟨0, by omega⟩⟩
    exact Module.FaithfullyFlat.of_linearEquiv _ (Fin (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootEquation.{u} p r0).natDegree →₀ LaurentPolynomial (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
      (AdjoinRoot.powerBasisAux' hm).repr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.flat_surjective_rootPowerMap (h : 1 ≤ r0) : Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap.{u} p r0) ∧ Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap.{u} p r0) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.rootPowerMap_eq_spec]
  exact (flat_and_surjective_SpecMap_iff _).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.faithfullyFlat_rootPowerHom p r0 h)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorConstruction.RootPowerMapFlatness
