import Desingularization.FunctorialResolution.JetTubes.CoactionActions
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

set_option synthInstance.maxHeartbeats 200000

variable {k : Type u} [Field k] {r L1 : ℕ}

abbrev TorusFunctionField (k : Type u) [Field k] (L1 r : ℕ) : Type u := FractionRing (MvPolynomial (Fin (r + 2)) (ExtendedFunctionField k L1 r))

abbrev torusCoordinate (k : Type u) [Field k] (L1 r : ℕ) (i : Fin (r + 2)) : TorusFunctionField k L1 r :=
  algebraMap (MvPolynomial (Fin (r + 2)) (ExtendedFunctionField k L1 r)) _ (X i)

theorem torusCoordinate_ne_zero (i : Fin (r + 2)) : torusCoordinate k L1 r i ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (MvPolynomial (Fin (r + 2)) (ExtendedFunctionField k L1 r)) (TorusFunctionField k L1 r)
  exact X_ne_zero i (hinj (by rw [map_zero]; exact h))

def genericTorusMatrix : GL (Fin r) (TorusFunctionField k L1 r) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun a => torusCoordinate k L1 r (Fin.castAdd 2 a))
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun a _ => torusCoordinate_ne_zero _)

def genericTorusUnit : (TorusFunctionField k L1 r)ˣ := Units.mk0 (torusCoordinate k L1 r (Fin.natAdd r 0)) (torusCoordinate_ne_zero _)

def genericTorusSecondUnit : (TorusFunctionField k L1 r)ˣ := Units.mk0 (torusCoordinate k L1 r (Fin.natAdd r 1)) (torusCoordinate_ne_zero _)

theorem genericTorusMatrix_coe : ((genericTorusMatrix (k := k) (r := r) (L1 := L1) : GL (Fin r) (TorusFunctionField k L1 r)) : Matrix (Fin r) (Fin r) (TorusFunctionField k L1 r)) =
    Matrix.diagonal fun a => torusCoordinate k L1 r (Fin.castAdd 2 a) := rfl

theorem genericTorusMatrix_apply (a b : Fin r) :
    ((genericTorusMatrix (k := k) (r := r) (L1 := L1) : GL (Fin r) (TorusFunctionField k L1 r)) : Matrix (Fin r) (Fin r) (TorusFunctionField k L1 r)) a b =
    if a = b then torusCoordinate k L1 r (Fin.castAdd 2 a) else 0 := by
  rw [genericTorusMatrix_coe, Matrix.diagonal_apply]

theorem genericTorusMatrix_inv_apply (a b : Fin r) :
    ((genericTorusMatrix (k := k) (L1 := L1))⁻¹ : GL (Fin r) (TorusFunctionField k L1 r)) a b = if a = b then (torusCoordinate k L1 r (Fin.castAdd 2 a))⁻¹ else 0 := by
  have h : (((genericTorusMatrix (k := k) (r := r) (L1 := L1))⁻¹ : GL (Fin r) (TorusFunctionField k L1 r)) : Matrix (Fin r) (Fin r) (TorusFunctionField k L1 r)) =
      Matrix.diagonal fun a => (torusCoordinate k L1 r (Fin.castAdd 2 a))⁻¹ := by
    rw [Matrix.coe_units_inv, genericTorusMatrix_coe]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (torusCoordinate_ne_zero _)
  rw [h, Matrix.diagonal_apply]

def genericTorusPoint : MvPolynomial (Coordinate r 0) k →ₐ[k] TorusFunctionField k L1 r :=
  aeval fun x => restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (X (embedVariables r (L1 + r) x))

private theorem genericTorusPoint_X (x : Coordinate r 0) :
    genericTorusPoint (L1 := L1) (X x) = restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (X (embedVariables r (L1 + r) x)) := by
  rw [genericTorusPoint, aeval_X]

private theorem restrictToTorus_C_aux (a : ExtendedFunctionField k L1 r) :
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (C a) = algebraMap (ExtendedFunctionField k L1 r) (TorusFunctionField k L1 r) a := by
  rw [restrictToTorus, eval₂Hom_C]

theorem genericTorusPoint_eq (p : MvPolynomial (Coordinate r 0) k) : genericTorusPoint (L1 := L1) p =
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (map (algebraMap k (ExtendedFunctionField k L1 r)) (rename (embedVariables r (L1 + r)) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [genericTorusPoint, aeval_C, rename_C, map_C, restrictToTorus_C_aux]
    exact IsScalarTower.algebraMap_apply k (ExtendedFunctionField k L1 r) (TorusFunctionField k L1 r) a
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p x hp => rw [map_mul, hp, map_mul, map_mul, map_mul, rename_X, map_X, genericTorusPoint_X]

private theorem restrictToTorus_X_linear (a b : Fin r) :
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (X (Coordinate.linear a b)) = if a = b then torusCoordinate k L1 r (Fin.castAdd 2 a) else 0 := by
  rw [restrictToTorus, eval₂Hom_X']

private theorem restrictToTorus_X_firstTorus :
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (X Coordinate.firstTorus) = torusCoordinate k L1 r (Fin.natAdd r 0) := by
  rw [restrictToTorus, eval₂Hom_X']

private theorem restrictToTorus_X_secondTorus :
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (X Coordinate.secondTorus) = torusCoordinate k L1 r (Fin.natAdd r 1) := by
  rw [restrictToTorus, eval₂Hom_X']

private theorem restrictToTorus_X_translation (l : Fin (L1 + r)) :
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (X (Coordinate.translation l)) = 0 := by
  rw [restrictToTorus, eval₂Hom_X']

theorem evalTorus_determinant : restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (detPolyExtended k L1 r) =
    (∏ a : Fin r, torusCoordinate k L1 r (Fin.castAdd 2 a)) * torusCoordinate k L1 r (Fin.natAdd r 0) * torusCoordinate k L1 r (Fin.natAdd r 1) := by
  have hM : (restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r)).mapMatrix
      (Matrix.of fun a b => (X (Coordinate.linear a b) : MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r))) =
      Matrix.diagonal fun a => torusCoordinate k L1 r (Fin.castAdd 2 a) := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, restrictToTorus_X_linear, Matrix.diagonal_apply]
  rw [detPolyExtended, determinant, map_mul, map_mul, RingHom.map_det, hM, Matrix.det_diagonal,
    restrictToTorus_X_firstTorus, restrictToTorus_X_secondTorus]

theorem evalTorus_determinant_ne_zero : restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (detPolyExtended k L1 r) ≠ 0 := by
  rw [evalTorus_determinant]
  refine mul_ne_zero (mul_ne_zero ?_ (torusCoordinate_ne_zero _)) (torusCoordinate_ne_zero _)
  exact Finset.prod_ne_zero_iff.2 fun a _ => torusCoordinate_ne_zero _

theorem genericTorusPoint_determinant : genericTorusPoint (L1 := L1) (determinant r 0 k) = restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (detPolyExtended k L1 r) := by
  rw [genericTorusPoint_eq]
  congr 1
  rw [detPolyExtended, determinant, determinant, map_mul, map_mul, map_mul, map_mul, AlgHom.map_det, RingHom.map_det, rename_X, rename_X, map_X, map_X]
  congr 3
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, rename_X, map_X]
  rfl

theorem isUnit_genericTorusPoint : IsUnit (genericTorusPoint (L1 := L1) (determinant r 0 k)) := by
  rw [genericTorusPoint_determinant]
  exact (evalTorus_determinant_ne_zero).isUnit

variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ)

abbrev torusMatrix : Matrix (Fin (L1 + r)) (Fin (L1 + r)) (TorusFunctionField k L1 r) :=
  representationEval (extendedRepresentation ρ1 M) (genericTorusMatrix (k := k) (r := r) (L1 := L1)) genericTorusUnit genericTorusSecondUnit

theorem pointValue_genericTorusPoint : valueMatrix (extendedRepresentation ρ1 M) (genericTorusPoint (L1 := L1)) isUnit_genericTorusPoint = torusMatrix ρ1 M := by
  unfold valueMatrix torusMatrix
  congr 1
  · apply Matrix.GeneralLinearGroup.ext
    intro a b
    rw [groupElement_apply, genericTorusMatrix_apply, genericTorusPoint_X]
    exact restrictToTorus_X_linear a b
  · apply Units.ext
    rw [unitU_val, genericTorusPoint_X, genericTorusUnit, Units.val_mk0]
    exact restrictToTorus_X_firstTorus
  · apply Units.ext
    rw [unitV_val, genericTorusPoint_X, genericTorusSecondUnit, Units.val_mk0]
    exact restrictToTorus_X_secondTorus

theorem torusMatrix_transverse_transverse (j j' : Fin r) : torusMatrix ρ1 M (Fin.natAdd L1 j) (Fin.natAdd L1 j') =
    ((genericTorusUnit⁻¹ : (TorusFunctionField k L1 r)ˣ) : TorusFunctionField k L1 r) ^ M * ((genericTorusMatrix⁻¹ : GL (Fin r) (TorusFunctionField k L1 r)) : Matrix _ _ _) j' j := by
  rw [torusMatrix, evalRepresentation_extendedRepresentation, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]

theorem torusMatrix_transverse_constant_eq_zero (j : Fin r) (i : Fin L1) : torusMatrix ρ1 M (Fin.natAdd L1 j) (Fin.castAdd r i) = 0 := by
  rw [torusMatrix, evalRepresentation_extendedRepresentation, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

theorem torusMatrix_constant_constant (i i' : Fin L1) : torusMatrix ρ1 M (Fin.castAdd r i) (Fin.castAdd r i') =
    ((genericTorusUnit⁻¹ : (TorusFunctionField k L1 r)ˣ) : TorusFunctionField k L1 r) ^ M * representationEval ρ1 genericTorusMatrix genericTorusUnit genericTorusSecondUnit i i' := by
  rw [torusMatrix, evalRepresentation_extendedRepresentation, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]

theorem torusMatrix_constant_transverse_eq_zero (i : Fin L1) (j : Fin r) : torusMatrix ρ1 M (Fin.castAdd r i) (Fin.natAdd L1 j) = 0 := by
  rw [torusMatrix, evalRepresentation_extendedRepresentation, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

theorem evalTorus_representation_entry (l m : Fin (L1 + r)) :
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (map (algebraMap k (ExtendedFunctionField k L1 r)) ((extendedGammaData ρ1 hρ1 M).matrix l m)) =
      restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (detPolyExtended k L1 r) ^ (extendedGammaData ρ1 hρ1 M).determinantExponent *
        torusMatrix ρ1 M l m := by
  have e1 : (extendedGammaData ρ1 hρ1 M).matrix l m = rename (embedVariables r (L1 + r)) (numerator (extendedRepresentation ρ1 M) l m) := rfl
  have e2 : (extendedGammaData ρ1 hρ1 M).determinantExponent = denominatorExponent (extendedRepresentation ρ1 M) := rfl
  rw [e1, e2, ← genericTorusPoint_eq, apply_numerator_eq (extendedRepresentation ρ1 M) genericTorusPoint isUnit_genericTorusPoint,
    genericTorusPoint_determinant, pointValue_genericTorusPoint]

theorem evalTorus_coordinate_numerator (l : Fin (L1 + r)) : restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (yNumerator (extendedGammaData ρ1 hρ1 M) M l) =
    restrictToTorus r (L1 + r) (ExtendedFunctionField k L1 r) (detPolyExtended k L1 r) ^ (extendedGammaData ρ1 hρ1 M).determinantExponent * torusCoordinate k L1 r (Fin.natAdd r 0) ^ M *
      ∑ m, torusMatrix ρ1 M l m * algebraMap (ExtendedFunctionField k L1 r) (TorusFunctionField k L1 r) (extendedCoord k (yVar m)) := by
  rw [yNumerator, map_add, map_mul, map_mul, map_mul, map_mul, restrictToTorus_X_translation, mul_zero, zero_mul, add_zero,
    map_pow, restrictToTorus_X_firstTorus, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, evalTorus_representation_entry, restrictToTorus_C_aux]
  ring

private theorem prod_zpow_single_aux {G : Type*} [Field G] {n : ℕ} (x : Fin n → G) (j : Fin n) (e : ℤ) :
    ∏ i, x i ^ (Pi.single j e : Fin n → ℤ) i = x j ^ e := by
  rw [Fintype.prod_eq_single j fun i hi => by rw [Pi.single_eq_of_ne hi, zpow_zero], Pi.single_eq_same]

theorem isWeight_parameter : IsWeightVector (extendedCoaction ρ1 hρ1 M) (Pi.single (Fin.natAdd r 0) 1) (extendedCoord k (tVar : ExtendedVariables L1 r)) := by
  refine ⟨C (extendedCoord k tVar) * X Coordinate.firstTorus, 1, ?_, ?_, ?_⟩
  · rw [map_one]
    exact one_ne_zero
  · rw [extendedCoaction_tVar, map_one, mul_one, map_mul, toFractionField_C]
  · rw [map_one, mul_one, map_mul, restrictToTorus_C_aux, restrictToTorus_X_firstTorus, prod_zpow_single_aux, zpow_one]

theorem isWeight_transverse_coordinate (j : Fin r) :
    IsWeightVector (extendedCoaction ρ1 hρ1 M) (Pi.single (Fin.castAdd 2 j) (-1)) (extendedCoord k (Sum.inr (Sum.inr j) : ExtendedVariables L1 r)) := by
  have hα := variableImage_mul_detPoly_pow (extendedGammaData ρ1 hρ1 M) M (Sum.inr (Sum.inr j))
  rw [← coaction_extendedCoord] at hα
  refine ⟨yNumerator (extendedGammaData ρ1 hρ1 M) M (Fin.natAdd L1 j), detPolyExtended k L1 r ^ (extendedGammaData ρ1 hρ1 M).determinantExponent, ?_, ?_, ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ evalTorus_determinant_ne_zero
  · rw [map_pow]
    exact hα
  · rw [evalTorus_coordinate_numerator, map_pow, Fin.sum_univ_add]
    simp only [torusMatrix_transverse_constant_eq_zero, zero_mul, Finset.sum_const_zero, zero_add,
      torusMatrix_transverse_transverse, genericTorusMatrix_inv_apply, yVar_natAdd, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [prod_zpow_single_aux, zpow_neg_one, Units.val_inv_eq_inv_val, genericTorusUnit, Units.val_mk0]
    have h0 := torusCoordinate_ne_zero (k := k) (L1 := L1) (Fin.natAdd r 0)
    rw [inv_pow]
    field_simp

theorem isWeight_constant_coordinate (i : Fin L1) (l : Fin (r + 2) → ℤ)
    (hl : representationEval ρ1 (genericTorusMatrix (k := k) (r := r) (L1 := L1)) genericTorusUnit genericTorusSecondUnit i i = ∏ a, torusCoordinate k L1 r a ^ l a) :
    IsWeightVector (extendedCoaction ρ1 hρ1 M) l (extendedCoord k (Sum.inl i : ExtendedVariables L1 r)) := by
  have hdiag : (representationEval ρ1 (genericTorusMatrix (k := k) (r := r) (L1 := L1)) genericTorusUnit genericTorusSecondUnit).IsDiag :=
    (hρ1 (TorusFunctionField k L1 r)).2.2 _ _ _ (by rw [genericTorusMatrix_coe]; exact Matrix.isDiag_diagonal _)
  have hα := variableImage_mul_detPoly_pow (extendedGammaData ρ1 hρ1 M) M (Sum.inl i)
  rw [← coaction_extendedCoord] at hα
  refine ⟨yNumerator (extendedGammaData ρ1 hρ1 M) M (Fin.castAdd r i), detPolyExtended k L1 r ^ (extendedGammaData ρ1 hρ1 M).determinantExponent, ?_, ?_, ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ evalTorus_determinant_ne_zero
  · rw [map_pow]
    exact hα
  · rw [evalTorus_coordinate_numerator, map_pow, Fin.sum_univ_add]
    simp only [torusMatrix_constant_transverse_eq_zero, zero_mul, Finset.sum_const_zero, add_zero,
      torusMatrix_constant_constant, yVar_castAdd]
    rw [Fintype.sum_eq_single i fun i' hi' => by rw [hdiag (Ne.symm hi'), mul_zero, zero_mul], hl,
      Units.val_inv_eq_inv_val, genericTorusUnit, Units.val_mk0]
    have h0 := torusCoordinate_ne_zero (k := k) (L1 := L1) (Fin.natAdd r 0)
    rw [inv_pow]
    field_simp

end

end Desingularization.FunctorialResolution.JetTubes
