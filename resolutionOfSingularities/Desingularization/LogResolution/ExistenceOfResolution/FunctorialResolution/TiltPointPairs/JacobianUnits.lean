import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalizationSmoothness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotients
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianUnits
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (xs : Finset (Fin n)) (γ : Fin n → ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.jacobian_entry (i j : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly xs γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ (pderiv j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation xs γ i))) = (if i = j then 1 else 0) +
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly.{u} (p := p) xs γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ (pderiv j (MvPolynomial.map (Int.castRingHom _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt xs γ i)))) * X i := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation, Derivation.map_sub, Derivation.map_add, RingHom.map_add, Derivation.leibniz, pderiv_X, pderiv_C, smul_eq_mul, mul_zero, sub_zero,
    Pi.single_apply, map_mul]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_mk (x := C (X (ULift.up i))), eval₂_C]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift, coe_eval₂Hom, eval₂_X]
  split_ifs <;> simp only [map_one, map_zero] <;> ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isUnit_jacobianDet {O : Type*} [CommRing O] [IsLocalRing O] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n →+* O)
    (hf : ∀ i, f (X i) ∈ IsLocalRing.maximalIdeal O) : IsUnit (f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.jacobianDet xs γ)) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.jacobianDet.{u} (p := p) xs γ = (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ)).mapMatrix
      (Matrix.of fun i j => pderiv j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation xs γ i))).det := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.jacobianDet, ← RingHom.comp_apply, RingHom.map_det]
  rw [hd, ← RingHom.comp_apply, RingHom.map_det]
  have hM : ((IsLocalRing.residue O).comp f).mapMatrix (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ)).mapMatrix
      (Matrix.of fun i j => pderiv j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation.{u} (p := p) xs γ i))) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.jacobian_entry, RingHom.map_add,
      RingHom.map_mul, (IsLocalRing.residue_eq_zero_iff _).2 (hf i), mul_zero, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  rw [hM, Matrix.det_one]
  exact one_ne_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isUnit_unitFactorProduct {O : Type*} [CommRing O] [IsLocalRing O] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n →+* O)
    (hf : ∀ i, f (X i) ∈ IsLocalRing.maximalIdeal O) : IsUnit (f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.unitFactorProduct xs γ)) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.unitFactorProduct, map_prod, map_prod]
  simp only [map_add, map_one, map_mul, (IsLocalRing.residue_eq_zero_iff _).2 (hf _), mul_zero, add_zero,
    Finset.prod_const_one]
  exact one_ne_zero

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianUnits
