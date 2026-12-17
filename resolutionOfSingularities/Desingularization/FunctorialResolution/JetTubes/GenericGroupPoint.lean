import Desingularization.FunctorialResolution.JetTubes.TorusCoordinates
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

set_option synthInstance.maxHeartbeats 200000

variable {k : Type u} [Field k] {r L1 : ℕ}

def genericGroupPoint : MvPolynomial (Coordinate r 0) k →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r) :=
  aeval fun x => toFractionField k L1 r (X (embedVariables r (L1 + r) x))

theorem genericGroupPoint_eq (p : MvPolynomial (Coordinate r 0) k) : genericGroupPoint (L1 := L1) p =
    toFractionField k L1 r (map (algebraMap k (ExtendedFunctionField k L1 r)) (rename (embedVariables r (L1 + r)) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, map_C, genericGroupPoint, aeval_C,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Coordinate r (L1 + r)) (ExtendedFunctionField k L1 r)), MvPolynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add, map_add]
  | mul_X p x hp =>
    rw [map_mul, hp, map_mul, map_mul, map_mul, rename_X, map_X]
    congr 1
    rw [genericGroupPoint, aeval_X]

theorem genericGroupPoint_determinant : genericGroupPoint (L1 := L1) (determinant r 0 k) = toFractionField k L1 r (detPolyExtended k L1 r) := by
  rw [genericGroupPoint_eq, ← detPoly_eq_rename, detPoly_map]

theorem isUnit_genericGroupPoint : IsUnit (genericGroupPoint (L1 := L1) (determinant r 0 k)) := by
  rw [genericGroupPoint_determinant]
  exact toFractionField_detPolyExtended_ne_zero.isUnit

abbrev genericGroupMatrix : GL (Fin r) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) := groupElement genericGroupPoint isUnit_genericGroupPoint

abbrev genericGroupUnit : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))ˣ := unitU (genericGroupPoint (k := k) (r := r) (L1 := L1)) isUnit_genericGroupPoint

abbrev genericGroupSecondUnit : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))ˣ := unitV (genericGroupPoint (k := k) (r := r) (L1 := L1)) isUnit_genericGroupPoint

theorem genericGroupUnit_val : ((genericGroupUnit (k := k) (r := r) (L1 := L1) : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))ˣ) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) =
    toFractionField k L1 r (X Coordinate.firstTorus) := by
  rw [unitU_val, genericGroupPoint, aeval_X]
  rfl

variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ)

theorem groupInclusion_representation_entry (l m : Fin (L1 + r)) :
    toFractionField k L1 r (map (algebraMap k (ExtendedFunctionField k L1 r)) ((extendedGammaData ρ1 hρ1 M).matrix l m)) =
      toFractionField k L1 r (detPolyExtended k L1 r) ^ (extendedGammaData ρ1 hρ1 M).determinantExponent * representationEval (extendedRepresentation ρ1 M) genericGroupMatrix genericGroupUnit genericGroupSecondUnit l m := by
  have h := apply_numerator_eq (extendedRepresentation ρ1 M) (genericGroupPoint (k := k) (r := r) (L1 := L1)) isUnit_genericGroupPoint l m
  rw [genericGroupPoint_eq, genericGroupPoint_determinant] at h
  exact h

private theorem genericGroup_matrix_div (l m : Fin (L1 + r)) :
    toFractionField k L1 r (map (algebraMap k (ExtendedFunctionField k L1 r)) ((extendedGammaData ρ1 hρ1 M).matrix l m)) /
        toFractionField k L1 r (detPolyExtended k L1 r) ^ (extendedGammaData ρ1 hρ1 M).determinantExponent =
      representationEval (extendedRepresentation ρ1 M) genericGroupMatrix genericGroupUnit genericGroupSecondUnit l m := by
  rw [groupInclusion_representation_entry, mul_div_cancel_left₀ _ (pow_ne_zero _ (toFractionField_detPolyExtended_ne_zero (k := k) (L1 := L1) (r := r)))]

private theorem extendedCoaction_yVar_eq (l : Fin (L1 + r)) :
    extendedCoaction ρ1 hρ1 M (extendedCoord k (yVar l)) =
      toFractionField k L1 r (X Coordinate.firstTorus) ^ M *
          ∑ m, representationEval (extendedRepresentation ρ1 M) genericGroupMatrix genericGroupUnit genericGroupSecondUnit l m *
            constantsToFractionField k L1 r (extendedCoord k (yVar m)) +
        (constantsToFractionField k L1 r (extendedCoord k tVar) * toFractionField k L1 r (X Coordinate.firstTorus)) ^ M *
          toFractionField k L1 r (X (Coordinate.translation l)) := by
  rw [extendedCoaction, coaction_yVar]
  simp only [genericGroup_matrix_div]

private theorem genericGroupUnit_pow_mul_inv_pow :
    toFractionField k L1 r (X Coordinate.firstTorus) ^ M *
        (((genericGroupUnit (k := k) (r := r) (L1 := L1))⁻¹ : (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))ˣ) :
          _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) ^ M = 1 := by
  rw [← genericGroupUnit_val, ← mul_pow, Units.mul_inv, one_pow]

theorem ambientCoaction_constant_coordinate (i : Fin L1) : extendedCoaction ρ1 hρ1 M (extendedCoord k (Sum.inl i : ExtendedVariables L1 r)) =
    ∑ i', representationEval ρ1 genericGroupMatrix genericGroupUnit genericGroupSecondUnit i i' * constantsToFractionField k L1 r (extendedCoord k (Sum.inl i' : ExtendedVariables L1 r)) +
      (constantsToFractionField k L1 r (extendedCoord k tVar) * toFractionField k L1 r (X Coordinate.firstTorus)) ^ M * toFractionField k L1 r (X (Coordinate.translation (Fin.castAdd r i))) := by
  have h := extendedCoaction_yVar_eq ρ1 hρ1 M (Fin.castAdd r i)
  rw [yVar_castAdd] at h
  rw [h, evalRepresentation_extendedRepresentation, Fin.sum_univ_add]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, yVar_castAdd,
    Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  linear_combination (representationEval ρ1 genericGroupMatrix genericGroupUnit genericGroupSecondUnit i i' *
    constantsToFractionField k L1 r (extendedCoord k (Sum.inl i' : ExtendedVariables L1 r))) * genericGroupUnit_pow_mul_inv_pow (k := k) (r := r) (L1 := L1) M

theorem ambientCoaction_transverse_coordinate (j : Fin r) : extendedCoaction ρ1 hρ1 M (extendedCoord k (Sum.inr (Sum.inr j) : ExtendedVariables L1 r)) =
    ∑ j', constantsToFractionField k L1 r (extendedCoord k (Sum.inr (Sum.inr j') : ExtendedVariables L1 r)) *
        ((genericGroupMatrix⁻¹ : GL (Fin r) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))) : Matrix (Fin r) (Fin r) _) j' j +
      (constantsToFractionField k L1 r (extendedCoord k tVar) * toFractionField k L1 r (X Coordinate.firstTorus)) ^ M * toFractionField k L1 r (X (Coordinate.translation (Fin.natAdd L1 j))) := by
  have h := extendedCoaction_yVar_eq ρ1 hρ1 M (Fin.natAdd L1 j)
  rw [yVar_natAdd] at h
  rw [h, evalRepresentation_extendedRepresentation, Fin.sum_univ_add]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, yVar_natAdd,
    Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  linear_combination (constantsToFractionField k L1 r (extendedCoord k (Sum.inr (Sum.inr j') : ExtendedVariables L1 r)) *
    ((genericGroupMatrix⁻¹ : GL (Fin r) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))) : Matrix (Fin r) (Fin r) _) j' j) *
    genericGroupUnit_pow_mul_inv_pow (k := k) (r := r) (L1 := L1) M

def GradingOfDiagonalWeights : Prop :=
  (∀ i, ∃ w : Fin (r + 2) → ℤ,
      representationEval ρ1 (genericTorusMatrix (k := k) (r := r) (L1 := L1)) genericTorusUnit genericTorusSecondUnit i i = ∏ a, torusCoordinate k L1 r a ^ w a) →
    ∃ G : Desingularization.LogRegularModels.TorusGrading k (ExtendedFunctionField k L1 r) (r + 2), ∀ l f, f ∈ G.pc l ↔ IsWeightVector (extendedCoaction ρ1 hρ1 M) l f

end

end Desingularization.FunctorialResolution.JetTubes
