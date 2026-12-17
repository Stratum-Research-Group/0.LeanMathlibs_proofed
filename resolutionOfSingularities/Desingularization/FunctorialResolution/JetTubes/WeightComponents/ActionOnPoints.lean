import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.JetTubes.GenericGroupPoint
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

namespace WeightComponents

variable {k : Type u} [Field k] {r L1 : ℕ}

def polynomialSubalgebra (k : Type u) [Field k] (L1 r : ℕ) : Subalgebra k (ExtendedFunctionField k L1 r) :=
  (IsScalarTower.toAlgHom k (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r)).range

set_option maxHeartbeats 1000000 in
def actionOnPoints (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (M : ℕ) {Λ : Type u} [CommRing Λ] [Algebra k Λ]
    (g₀ : GL (Fin r) Λ) (u v : Λˣ) (t₁ : Fin L1 → Λ) (tx : Fin r → Λ) (P : ExtendedVariables L1 r → Λ) : ExtendedVariables L1 r → Λ :=
  Sum.elim ((representationEval ρ1 g₀ u v).mulVec (P ∘ Sum.inl) + ((u : Λ) * P (Sum.inr (Sum.inl ()))) ^ M • t₁)
    (Sum.elim (fun _ => (u : Λ) * P (Sum.inr (Sum.inl ())))
      (Matrix.vecMul (P ∘ Sum.inr ∘ Sum.inr) ((g₀⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) +
        ((u : Λ) * P (Sum.inr (Sum.inl ()))) ^ M • tx))

theorem coordinate_mem_regularFunctions (w : ExtendedVariables L1 r) : constantsToFractionField k L1 r (extendedCoord k w) ∈ coordinateRing r (L1 + r) (polynomialSubalgebra k L1 r) := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, (AlgHom.mem_range _).2 ⟨X w, rfl⟩, rfl⟩))

theorem groupVariable_mem_regularFunctions (x : Coordinate r (L1 + r)) : toFractionField k L1 r (X x) ∈ coordinateRing r (L1 + r) (polynomialSubalgebra k L1 r) := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, rfl⟩))

theorem inv_det_mem_regularFunctions : (toFractionField k L1 r (detPolyExtended k L1 r))⁻¹ ∈ coordinateRing r (L1 + r) (polynomialSubalgebra k L1 r) := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inr rfl)

theorem generalLinear_congr {B : Type u} [CommRing B] [Algebra k B] {ψ ψ' : MvPolynomial (Coordinate r 0) k →ₐ[k] B} (e : ψ = ψ')
    (h : IsUnit (ψ (determinant r 0 k))) (h' : IsUnit (ψ' (determinant r 0 k))) : groupElement ψ h = groupElement ψ' h' := by
  subst e
  rfl

theorem generalLinear_map {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (f : B →ₐ[k] C)
    (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) (h' : IsUnit ((f.comp ψ) (determinant r 0 k))) :
    Matrix.GeneralLinearGroup.map (f : B →+* C) (groupElement ψ h) = groupElement (f.comp ψ) h' := by
  ext a b
  rfl

theorem generalLinear_inv_map {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (f : B →ₐ[k] C)
    (ψ : MvPolynomial (Coordinate r 0) k →ₐ[k] B) (h : IsUnit (ψ (determinant r 0 k))) (h' : IsUnit ((f.comp ψ) (determinant r 0 k)))
    (a b : Fin r) :
    f ((((groupElement ψ h)⁻¹ : GL (Fin r) B) : Matrix (Fin r) (Fin r) B) a b) =
      (((groupElement (f.comp ψ) h')⁻¹ : GL (Fin r) C) : Matrix (Fin r) (Fin r) C) a b := by
  rw [← generalLinear_map f ψ h h', ← map_inv]
  rfl

variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))} (hR : coordinateRing r (L1 + r) (polynomialSubalgebra k L1 r) ≤ R)
include hR

def groupCoordinateMap : MvPolynomial (Coordinate r 0) k →ₐ[k] R :=
  aeval fun x => ⟨toFractionField k L1 r (X (embedVariables r (L1 + r) x)), hR (groupVariable_mem_regularFunctions _)⟩

theorem val_comp_groupCoordinateMap : R.val.comp (groupCoordinateMap hR) = genericGroupPoint (k := k) (r := r) (L1 := L1) := by
  apply MvPolynomial.algHom_ext
  intro x
  rw [AlgHom.comp_apply, groupCoordinateMap, aeval_X, genericGroupPoint, aeval_X]
  rfl

theorem isUnit_groupCoordinateMap_det : IsUnit (groupCoordinateMap hR (determinant r 0 k)) := by
  have h1 : Subtype.val (groupCoordinateMap hR (determinant r 0 k)) = toFractionField k L1 r (detPolyExtended k L1 r) := by
    rw [← genericGroupPoint_determinant (k := k) (r := r) (L1 := L1), ← val_comp_groupCoordinateMap hR]
    rfl
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hR inv_det_mem_regularFunctions⟩, Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, OneMemClass.coe_one, h1]
  exact mul_inv_cancel₀ toFractionField_detPolyExtended_ne_zero

def coordinateInRing (w : ExtendedVariables L1 r) : R := ⟨constantsToFractionField k L1 r (extendedCoord k w), hR (coordinate_mem_regularFunctions w)⟩

def translationInRing (l : Fin (L1 + r)) : R := ⟨toFractionField k L1 r (X (Coordinate.translation l)), hR (groupVariable_mem_regularFunctions _)⟩

def firstUnitInRing : R := groupCoordinateMap hR (X Coordinate.firstTorus)

theorem coe_firstUnitInRing : ((firstUnitInRing hR : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) = toFractionField k L1 r (X Coordinate.firstTorus) := by
  rw [firstUnitInRing, groupCoordinateMap, aeval_X]
  rfl

variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ)

local instance : CommRing R := R.toCommRing
local instance : AddCommMonoid R := R.toCommRing.toAddCommMonoid

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1500000 in
noncomputable def coactionCoordinate : ExtendedVariables L1 r → R
  | .inl i => (∑ i' : Fin L1, valueMatrix (B := R) ρ1 (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR) i i' * coordinateInRing hR (Sum.inl i')) +
      (coordinateInRing hR tVar * firstUnitInRing hR) ^ M * translationInRing hR (Fin.castAdd r i)
  | .inr (.inl _) => coordinateInRing hR tVar * firstUnitInRing hR
  | .inr (.inr j) => (∑ j' : Fin r, coordinateInRing hR (Sum.inr (Sum.inr j')) *
      (((groupElement (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR))⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) j' j) +
      (coordinateInRing hR tVar * firstUnitInRing hR) ^ M * translationInRing hR (Fin.natAdd L1 j)

set_option maxHeartbeats 1000000 in
theorem coe_representationValue (i i' : Fin L1) :
    ((valueMatrix ρ1 (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR) i i' : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) = representationEval ρ1 genericGroupMatrix genericGroupUnit genericGroupSecondUnit i i' := by
  have e := congrFun (congrFun (valueMatrix_map (B := R) ρ1 (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR) R.val) i) i'
  rw [Matrix.map_apply] at e
  refine e.trans ?_
  rw [valueMatrix_congr ρ1 (val_comp_groupCoordinateMap hR) _ isUnit_genericGroupPoint]
  rfl

theorem coe_groupInverse_entry (a b : Fin r) :
    (((((groupElement (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR))⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) a b : R) :
      _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) = ((genericGroupMatrix⁻¹ : GL (Fin r) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r))) : Matrix _ _ _) a b := by
  have h' : IsUnit ((R.val.comp (groupCoordinateMap hR)) (determinant r 0 k)) := by
    rw [val_comp_groupCoordinateMap hR]
    exact isUnit_genericGroupPoint
  refine (generalLinear_inv_map R.val (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR) h' a b).trans ?_
  rw [generalLinear_congr (val_comp_groupCoordinateMap hR) h' isUnit_genericGroupPoint]

set_option maxHeartbeats 1000000 in
theorem coe_coactionCoordinate (w : ExtendedVariables L1 r) : ((coactionCoordinate hR ρ1 M w : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) = extendedCoaction ρ1 hρ1 M (extendedCoord k w) := by
  rcases w with i | ⟨⟩ | j
  · rw [ambientCoaction_constant_coordinate]
    change R.val (coactionCoordinate hR ρ1 M (Sum.inl i)) = _
    simp only [coactionCoordinate, map_add, map_sum, map_mul, map_pow, Subalgebra.coe_val, coe_representationValue,
      coe_firstUnitInRing]
    rfl
  · change _ = extendedCoaction ρ1 hρ1 M (extendedCoord k tVar)
    rw [extendedCoaction_tVar]
    change R.val (coactionCoordinate hR ρ1 M (Sum.inr (Sum.inl ()))) = _
    simp only [coactionCoordinate, map_mul, Subalgebra.coe_val, coe_firstUnitInRing]
    rfl
  · rw [ambientCoaction_transverse_coordinate]
    change R.val (coactionCoordinate hR ρ1 M (Sum.inr (Sum.inr j))) = _
    simp only [coactionCoordinate, map_add, map_sum, map_mul, map_pow, Subalgebra.coe_val, coe_groupInverse_entry,
      coe_firstUnitInRing]
    rfl

variable {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ψ : R →ₐ[k] Λ)

theorem isUnit_groupDet_at_point : IsUnit ((ψ.comp (groupCoordinateMap hR)) (determinant r 0 k)) := by
  exact (isUnit_groupCoordinateMap_det hR).map ψ

def groupPoint : GL (Fin r) Λ := groupElement (ψ.comp (groupCoordinateMap hR)) (isUnit_groupDet_at_point hR ψ)

def firstUnitPoint : Λˣ := unitU (ψ.comp (groupCoordinateMap hR)) (isUnit_groupDet_at_point hR ψ)

def secondUnitPoint : Λˣ := unitV (ψ.comp (groupCoordinateMap hR)) (isUnit_groupDet_at_point hR ψ)

def firstTranslationPoint : Fin L1 → Λ := fun i => ψ (translationInRing hR (Fin.castAdd r i))

def secondTranslationPoint : Fin r → Λ := fun j => ψ (translationInRing hR (Fin.natAdd L1 j))

def coordinatePoint : ExtendedVariables L1 r → Λ := fun w => ψ (coordinateInRing hR w)

theorem groupPoint_apply (a b : Fin r) : ((groupPoint hR ψ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) a b =
    ψ ⟨toFractionField k L1 r (X (Coordinate.linear a b)), hR (groupVariable_mem_regularFunctions _)⟩ := by
  rw [groupPoint, groupElement_apply, AlgHom.comp_apply, groupCoordinateMap, aeval_X]
  rfl

theorem firstUnitPoint_val : ((firstUnitPoint hR ψ : Λˣ) : Λ) = ψ ⟨toFractionField k L1 r (X Coordinate.firstTorus), hR (groupVariable_mem_regularFunctions _)⟩ := by
  rw [firstUnitPoint, unitU_val, AlgHom.comp_apply, groupCoordinateMap, aeval_X]
  rfl

theorem secondUnitPoint_val : ((secondUnitPoint hR ψ : Λˣ) : Λ) = ψ ⟨toFractionField k L1 r (X Coordinate.secondTorus), hR (groupVariable_mem_regularFunctions _)⟩ := by
  rw [secondUnitPoint, unitV_val, AlgHom.comp_apply, groupCoordinateMap, aeval_X]
  rfl

theorem coordinatePoint_apply (w : ExtendedVariables L1 r) : coordinatePoint hR ψ w = ψ ⟨constantsToFractionField k L1 r (extendedCoord k w), hR (coordinate_mem_regularFunctions w)⟩ := rfl

theorem map_representationValue (i i' : Fin L1) :
    ψ (valueMatrix ρ1 (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR) i i') = representationEval ρ1 (groupPoint hR ψ) (firstUnitPoint hR ψ) (secondUnitPoint hR ψ) i i' := by
  have e := congrFun (congrFun (valueMatrix_map (B := R) ρ1 (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR) ψ) i) i'
  rw [Matrix.map_apply] at e
  exact e

theorem map_firstUnitInRing : ψ (firstUnitInRing hR) = ((firstUnitPoint hR ψ : Λˣ) : Λ) := by
  rfl

theorem map_groupInverse_entry (a b : Fin r) :
    ψ ((((groupElement (groupCoordinateMap hR) (isUnit_groupCoordinateMap_det hR))⁻¹ : GL (Fin r) R) : Matrix (Fin r) (Fin r) R) a b) =
      (((groupPoint hR ψ)⁻¹ : GL (Fin r) Λ) : Matrix (Fin r) (Fin r) Λ) a b := by
  exact generalLinear_inv_map ψ _ _ (isUnit_groupDet_at_point hR ψ) a b

set_option maxHeartbeats 1000000 in
theorem map_coactionCoordinate (w : ExtendedVariables L1 r) :
    ψ (coactionCoordinate hR ρ1 M w) = actionOnPoints ρ1 M (groupPoint hR ψ) (firstUnitPoint hR ψ) (secondUnitPoint hR ψ) (firstTranslationPoint hR ψ) (secondTranslationPoint hR ψ) (coordinatePoint hR ψ) w := by
  rcases w with i | ⟨⟩ | j
  · simp only [coactionCoordinate, actionOnPoints, map_add, map_sum, map_mul, map_pow, map_representationValue,
      map_firstUnitInRing, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Function.comp_apply]
    rw [mul_comm (ψ (coordinateInRing hR tVar))]
    rfl
  · simp only [coactionCoordinate, actionOnPoints, map_mul, map_firstUnitInRing, Sum.elim_inr, Sum.elim_inl]
    exact mul_comm _ _
  · simp only [coactionCoordinate, actionOnPoints, map_add, map_sum, map_mul, map_pow, map_groupInverse_entry,
      map_firstUnitInRing, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      Function.comp_apply]
    rw [mul_comm (ψ (coordinateInRing hR tVar))]
    rfl

noncomputable def coactionInRing : MvPolynomial (ExtendedVariables L1 r) k →ₐ[k] R := aeval (coactionCoordinate hR ρ1 M)

theorem coe_coactionInRing (f : MvPolynomial (ExtendedVariables L1 r) k) :
    ((coactionInRing hR ρ1 M f : R) : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)) = extendedCoaction ρ1 hρ1 M (algebraMap _ (ExtendedFunctionField k L1 r) f) := by
  have h : R.val.comp (coactionInRing hR ρ1 M) =
      (extendedCoaction ρ1 hρ1 M).comp (IsScalarTower.toAlgHom k _ (ExtendedFunctionField k L1 r)) := by
    apply MvPolynomial.algHom_ext
    intro w
    rw [AlgHom.comp_apply, AlgHom.comp_apply, coactionInRing, aeval_X, IsScalarTower.toAlgHom_apply]
    exact coe_coactionCoordinate hR ρ1 hρ1 M w
  exact DFunLike.congr_fun h f

theorem coaction_mem (f : MvPolynomial (ExtendedVariables L1 r) k) : extendedCoaction ρ1 hρ1 M (algebraMap _ (ExtendedFunctionField k L1 r) f) ∈ R := by
  rw [← coe_coactionInRing hR ρ1 hρ1 M f]
  exact (coactionInRing hR ρ1 M f).2

theorem coaction_at_point (f : MvPolynomial (ExtendedVariables L1 r) k) :
    ψ ⟨extendedCoaction ρ1 hρ1 M (algebraMap _ (ExtendedFunctionField k L1 r) f), coaction_mem hR ρ1 hρ1 M f⟩ =
      aeval (actionOnPoints ρ1 M (groupPoint hR ψ) (firstUnitPoint hR ψ) (secondUnitPoint hR ψ) (firstTranslationPoint hR ψ) (secondTranslationPoint hR ψ) (coordinatePoint hR ψ)) f := by
  have e : (⟨extendedCoaction ρ1 hρ1 M (algebraMap _ (ExtendedFunctionField k L1 r) f), coaction_mem hR ρ1 hρ1 M f⟩ : R) =
      coactionInRing hR ρ1 M f :=
    Subtype.ext (coe_coactionInRing hR ρ1 hρ1 M f).symm
  have h : ψ.comp (coactionInRing hR ρ1 M) = aeval (actionOnPoints ρ1 M (groupPoint hR ψ) (firstUnitPoint hR ψ)
      (secondUnitPoint hR ψ) (firstTranslationPoint hR ψ) (secondTranslationPoint hR ψ) (coordinatePoint hR ψ)) := by
    apply MvPolynomial.algHom_ext
    intro w
    rw [AlgHom.comp_apply, coactionInRing, aeval_X, aeval_X]
    exact map_coactionCoordinate hR ρ1 M ψ w
  rw [e]
  exact DFunLike.congr_fun h f

theorem coaction_coordinate_at_point (w : ExtendedVariables L1 r) :
    ψ ⟨extendedCoaction ρ1 hρ1 M (extendedCoord k w), coaction_mem hR ρ1 hρ1 M (X w)⟩ =
      actionOnPoints ρ1 M (groupPoint hR ψ) (firstUnitPoint hR ψ) (secondUnitPoint hR ψ) (firstTranslationPoint hR ψ) (secondTranslationPoint hR ψ) (coordinatePoint hR ψ) w := by
  have h := coaction_at_point hR ρ1 hρ1 M ψ (X w)
  rw [aeval_X] at h
  exact h

end WeightComponents

namespace JetSetup

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem actionOnPoints_eq {Λ : Type u} [CommRing Λ] [Algebra k Λ] (g₀ : GL (Fin S.jetData.rank) Λ) (u v : Λˣ) (t₁ : Fin S.L → Λ)
    (tx : Fin S.jetData.rank → Λ) (P : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → Λ) :
    S.actOnPoint g₀ u v t₁ tx P = WeightComponents.actionOnPoints S.ρ S.M g₀ u v t₁ tx P := rfl

theorem coaction_eq_actionOnPoints (hρ : IsRepresentation S.ρ)
    {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) (ExtendedFunctionField k S.L S.jetData.rank))} (hR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (WeightComponents.polynomialSubalgebra k S.L S.jetData.rank) ≤ R)
    {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ψ : R →ₐ[k] Λ) (f : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    ψ ⟨extendedCoaction S.ρ hρ S.M (algebraMap _ (ExtendedFunctionField k S.L S.jetData.rank) f), WeightComponents.coaction_mem hR S.ρ hρ S.M f⟩ =
      aeval (S.actOnPoint (WeightComponents.groupPoint hR ψ) (WeightComponents.firstUnitPoint hR ψ) (WeightComponents.secondUnitPoint hR ψ) (WeightComponents.firstTranslationPoint hR ψ) (WeightComponents.secondTranslationPoint hR ψ) (WeightComponents.coordinatePoint hR ψ)) f := by
  rw [actionOnPoints_eq]
  exact WeightComponents.coaction_at_point hR S.ρ hρ S.M ψ f

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
