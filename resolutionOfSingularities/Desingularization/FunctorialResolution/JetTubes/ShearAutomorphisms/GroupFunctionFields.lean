import Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupPoint.GroupPoints
import Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.FieldAutomorphismsOfLocalizations
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.Normalization
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.Functorial.StableCharts

universe u

namespace Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms

noncomputable section

variable (k : Type u) [Field k] (L1 r : ℕ)

abbrev GroupPolynomialRing : Type u := MvPolynomial (Coordinate r (L1 + r) ⊕ ExtendedVariables L1 r) k

abbrev GroupFunctionField : Type u := _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r (L1 + r) (ExtendedFunctionField k L1 r)

def evalGroupPolynomial : GroupPolynomialRing k L1 r →ₐ[k] GroupFunctionField k L1 r :=
  aeval (Sum.elim (fun x => toFractionField k L1 r (X x)) (fun w => constantsToFractionField k L1 r (extendedCoord k w)))

variable {k L1 r}

theorem evalGroupPolynomial_X_inl (x : Coordinate r (L1 + r)) : evalGroupPolynomial k L1 r (X (Sum.inl x)) = toFractionField k L1 r (X x) := by
  rw [evalGroupPolynomial, aeval_X]; rfl

theorem evalGroupPolynomial_X_inr (w : ExtendedVariables L1 r) : evalGroupPolynomial k L1 r (X (Sum.inr w)) = constantsToFractionField k L1 r (extendedCoord k w) := by
  rw [evalGroupPolynomial, aeval_X]; rfl

def polynomialSubalgebraEquiv : MvPolynomial (ExtendedVariables L1 r) k ≃ₐ[k] WeightComponents.polynomialSubalgebra k L1 r :=
  AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r))
    (IsFractionRing.injective (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r))

theorem polynomialSubalgebraEquiv_apply (p : MvPolynomial (ExtendedVariables L1 r) k) :
    ((polynomialSubalgebraEquiv (k := k) (L1 := L1) (r := r) p : WeightComponents.polynomialSubalgebra k L1 r) : ExtendedFunctionField k L1 r) = algebraMap _ (ExtendedFunctionField k L1 r) p := rfl

theorem isFrac_polynomialSubalgebra : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (WeightComponents.polynomialSubalgebra k L1 r) := by
  intro x
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (ExtendedVariables L1 r) k) x
  refine ⟨algebraMap _ _ p, ⟨p, rfl⟩, algebraMap _ _ q, ⟨q, rfl⟩, ?_, rfl⟩
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq

def groupPolynomialRingEquiv : GroupPolynomialRing k L1 r ≃+* MvPolynomial (Coordinate r (L1 + r)) (WeightComponents.polynomialSubalgebra k L1 r) :=
  (sumRingEquiv k (Coordinate r (L1 + r)) (ExtendedVariables L1 r)).trans
    (mapEquiv (Coordinate r (L1 + r)) (polynomialSubalgebraEquiv (k := k) (L1 := L1) (r := r)).toRingEquiv)

theorem emb_groupPolynomialRingEquiv (p : GroupPolynomialRing k L1 r) : Desingularization.Functorial.StableCharts.toFunctionField r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) (groupPolynomialRingEquiv p) = evalGroupPolynomial k L1 r p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [groupPolynomialRingEquiv, evalGroupPolynomial, Desingularization.Functorial.StableCharts.toFunctionField_C,
      Desingularization.Functorial.StableCharts.algebraMap_base_field, Desingularization.Functorial.StableCharts.algebraMap_ground_field]
    rw [polynomialSubalgebraEquiv_apply, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases v with x | w
    · simp [groupPolynomialRingEquiv, evalGroupPolynomial, Desingularization.Functorial.StableCharts.toFunctionField_X]
    · simp [groupPolynomialRingEquiv, evalGroupPolynomial, Desingularization.Functorial.StableCharts.toFunctionField_C]
      rw [polynomialSubalgebraEquiv_apply]

theorem isFractionRing_groupPolynomialRing : @IsFractionRing (GroupPolynomialRing k L1 r) _ (GroupFunctionField k L1 r) _ (evalGroupPolynomial k L1 r).toRingHom.toAlgebra := by
  letI : Algebra (MvPolynomial (Coordinate r (L1 + r)) (WeightComponents.polynomialSubalgebra k L1 r)) (GroupFunctionField k L1 r) :=
    (Desingularization.Functorial.StableCharts.toFunctionField r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r)).toAlgebra
  haveI := CoefficientExtension.isFractionRing_extension (r := r) (L := L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) isFrac_polynomialSubalgebra
  letI : Algebra (GroupPolynomialRing k L1 r) (GroupFunctionField k L1 r) := (evalGroupPolynomial k L1 r).toRingHom.toAlgebra
  exact isFractionRing_of_ringEquiv groupPolynomialRingEquiv emb_groupPolynomialRingEquiv

variable (k L1 r) in
def determinantPolynomial : GroupPolynomialRing k L1 r := rename Sum.inl (determinant r (L1 + r) k)

theorem determinantPolynomial_ne_zero : determinantPolynomial k L1 r ≠ 0 := by
  intro h
  exact detPoly_ne_zero (r := r) (L1 + r) k ((rename_injective Sum.inl Sum.inl_injective) (h.trans (map_zero _).symm))

variable (k L1 r) in
abbrev GroupCoordinateRing : Type u := Localization.Away (determinantPolynomial k L1 r)

abbrev coordVar (v : Coordinate r (L1 + r) ⊕ ExtendedVariables L1 r) : GroupCoordinateRing k L1 r := algebraMap (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) (X v)

theorem aeval_determinantPolynomial {B : Type u} [CommRing B] [Algebra k B] (c : Coordinate r (L1 + r) ⊕ ExtendedVariables L1 r → B) :
    aeval c (determinantPolynomial k L1 r) = aeval (fun x => c (Sum.inl (embedVariables r (L1 + r) x))) (determinant r 0 k) := by
  rw [determinantPolynomial, aeval_rename, detPoly_eq_rename (r := r) (L1 + r) k, aeval_rename] <;> rfl

theorem aeval_coordVar (p : GroupPolynomialRing k L1 r) : aeval (fun v => coordVar (k := k) v) p = algebraMap (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) p := by
  have h : aeval (fun v => coordVar (k := k) (L1 := L1) (r := r) v) = IsScalarTower.toAlgHom k (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) :=
    MvPolynomial.algHom_ext fun v => by rw [aeval_X]; rfl
  rw [h]; rfl

theorem isUnit_genericPoint_determinant : IsUnit (aeval ((fun x => coordVar (k := k) (L1 := L1) (Sum.inl x)) ∘ embedVariables r (L1 + r)) (determinant r 0 k)) := by
  have h := aeval_determinantPolynomial (k := k) (L1 := L1) (r := r) (fun v => coordVar (k := k) (L1 := L1) (r := r) v)
  rw [aeval_coordVar] at h
  have hu : IsUnit (algebraMap (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) (determinantPolynomial k L1 r)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [h] at hu
  exact hu

variable (k L1 r) in
def genericPoint : ShearAutomorphisms.GroupPoint r L1 (GroupCoordinateRing k L1 r) := GroupPoint.ofCoords (fun x => coordVar (Sum.inl x)) isUnit_genericPoint_determinant

variable (k L1 r) in
def genericCoords : ExtendedVariables L1 r → GroupCoordinateRing k L1 r := fun w => coordVar (Sum.inr w)

theorem genericPoint_coords (x : Coordinate r (L1 + r)) : GroupPoint.coords (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) x = coordVar (Sum.inl x) := by
  exact GroupPoint.coords_ofCoords (k := k) _ _ x

variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (M : ℕ)

theorem isUnit_shearMap_determinant : IsUnit (aeval (Sum.elim (fun x => coordVar (k := k) (L1 := L1) (Sum.inl x))
    (GroupPoint.act ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) (genericCoords k L1 r))) (determinantPolynomial k L1 r)) := by
  rw [aeval_determinantPolynomial]
  exact isUnit_genericPoint_determinant

theorem isUnit_inversionMap_determinant : IsUnit (aeval (Sum.elim (GroupPoint.coords (GroupPoint.inv ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r))) (genericCoords k L1 r)) (determinantPolynomial k L1 r)) := by
  rw [aeval_determinantPolynomial]
  exact GroupPoint.isUnit_det_coords (k := k) _

def shearMap : GroupCoordinateRing k L1 r →ₐ[k] GroupCoordinateRing k L1 r :=
  IsLocalization.Away.liftAlgHom (S := GroupCoordinateRing k L1 r) (determinantPolynomial k L1 r) (isUnit_shearMap_determinant ρ1 M)

def inversionMap : GroupCoordinateRing k L1 r →ₐ[k] GroupCoordinateRing k L1 r :=
  IsLocalization.Away.liftAlgHom (S := GroupCoordinateRing k L1 r) (determinantPolynomial k L1 r) (isUnit_inversionMap_determinant ρ1 M)

private theorem liftAlgHom_algebraMap_eq_aeval {c : Coordinate r (L1 + r) ⊕ ExtendedVariables L1 r → GroupCoordinateRing k L1 r}
    (h : IsUnit (aeval c (determinantPolynomial k L1 r))) (p : GroupPolynomialRing k L1 r) :
    IsLocalization.Away.liftAlgHom (S := GroupCoordinateRing k L1 r) (determinantPolynomial k L1 r) h
      (algebraMap (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) p) = aeval c p := by
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem shearMap_coordVar_inl (x : Coordinate r (L1 + r)) : shearMap ρ1 M (coordVar (Sum.inl x)) = coordVar (k := k) (L1 := L1) (Sum.inl x) := by
  rw [shearMap, liftAlgHom_algebraMap_eq_aeval, aeval_X]; rfl

theorem shearMap_coordVar_inr (w : ExtendedVariables L1 r) : shearMap ρ1 M (coordVar (Sum.inr w)) = GroupPoint.act ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) (genericCoords k L1 r) w := by
  rw [shearMap, liftAlgHom_algebraMap_eq_aeval, aeval_X]; rfl

theorem inversionMap_coordVar_inl (x : Coordinate r (L1 + r)) : inversionMap ρ1 M (coordVar (Sum.inl x)) = GroupPoint.coords (GroupPoint.inv ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r)) x := by
  rw [inversionMap, liftAlgHom_algebraMap_eq_aeval, aeval_X]; rfl

theorem inversionMap_coordVar_inr (w : ExtendedVariables L1 r) : inversionMap ρ1 M (coordVar (Sum.inr w)) = coordVar (k := k) (L1 := L1) (Sum.inr w) := by
  rw [inversionMap, liftAlgHom_algebraMap_eq_aeval, aeval_X]; rfl

theorem map_shearMap_genericPoint : GroupPoint.map (shearMap ρ1 M) (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) = _root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r := by
  apply GroupPoint.ext_coords
  intro x
  rw [GroupPoint.coords_map, genericPoint_coords, shearMap_coordVar_inl]

theorem map_inversionMap_genericPoint : GroupPoint.map (inversionMap ρ1 M) (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) = GroupPoint.inv ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) := by
  apply GroupPoint.ext_coords
  intro x
  rw [GroupPoint.coords_map, genericPoint_coords, inversionMap_coordVar_inl]

variable {ρ1} (hρ : IsRepresentation ρ1)
include hρ

theorem inversionMap_comp_inversionMap : (inversionMap ρ1 M).comp (inversionMap ρ1 M) = AlgHom.id k (GroupCoordinateRing k L1 r) := by
  refine algHom_ext_away_mvPolynomial (determinantPolynomial k L1 r) (fun v => ?_)
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  rcases v with x | w
  · show inversionMap ρ1 M (inversionMap ρ1 M (coordVar (Sum.inl x))) = coordVar (Sum.inl x)
    have h := GroupPoint.coords_map (inversionMap ρ1 M) (GroupPoint.inv ρ1 M (genericPoint k L1 r)) x
    rw [GroupPoint.map_inv, map_inversionMap_genericPoint, GroupPoint.inv_inv M hρ, genericPoint_coords] at h
    rw [inversionMap_coordVar_inl, ← h]
  · show inversionMap ρ1 M (inversionMap ρ1 M (coordVar (Sum.inr w))) = coordVar (Sum.inr w)
    rw [inversionMap_coordVar_inr, inversionMap_coordVar_inr]

theorem map_shearMap_comp_inversionMap_genericPoint : GroupPoint.map ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) = GroupPoint.inv ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) := by
  rw [← GroupPoint.map_map, map_inversionMap_genericPoint, GroupPoint.map_inv, map_shearMap_genericPoint]

theorem shearMap_comp_inversionMap_sq : ((shearMap ρ1 M).comp (inversionMap ρ1 M)).comp ((shearMap ρ1 M).comp (inversionMap ρ1 M)) = AlgHom.id k (GroupCoordinateRing k L1 r) := by
  have hφ := map_shearMap_comp_inversionMap_genericPoint (k := k) (L1 := L1) (r := r) M hρ
  have h1 : ∀ x, ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (coordVar (Sum.inl x)) =
      GroupPoint.coords (GroupPoint.inv ρ1 M (genericPoint k L1 r)) x := fun x => by
    have h := GroupPoint.coords_map ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (genericPoint k L1 r) x
    rw [hφ, genericPoint_coords] at h
    exact h.symm
  have h2 : ∀ w, ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (coordVar (Sum.inr w)) =
      GroupPoint.act ρ1 M (genericPoint k L1 r) (genericCoords k L1 r) w := fun w => by
    rw [AlgHom.comp_apply, inversionMap_coordVar_inr, shearMap_coordVar_inr]
  refine algHom_ext_away_mvPolynomial (determinantPolynomial k L1 r) (fun v => ?_)
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  rcases v with x | w
  · show ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (((shearMap ρ1 M).comp (inversionMap ρ1 M)) (coordVar (Sum.inl x))) = coordVar (Sum.inl x)
    rw [h1]
    have h := GroupPoint.coords_map ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (GroupPoint.inv ρ1 M (genericPoint k L1 r)) x
    rw [GroupPoint.map_inv, hφ, GroupPoint.inv_inv M hρ, genericPoint_coords] at h
    exact h.symm
  · show ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (((shearMap ρ1 M).comp (inversionMap ρ1 M)) (coordVar (Sum.inr w))) = coordVar (Sum.inr w)
    rw [h2, GroupPoint.map_act, hφ]
    have e : (fun w => ((shearMap ρ1 M).comp (inversionMap ρ1 M)) (genericCoords k L1 r w)) =
        GroupPoint.act ρ1 M (genericPoint k L1 r) (genericCoords k L1 r) := funext h2
    rw [e, GroupPoint.act_inv_act M hρ]
    rfl

def inversionEquiv : GroupCoordinateRing k L1 r ≃ₐ[k] GroupCoordinateRing k L1 r := AlgEquiv.ofAlgHom (inversionMap ρ1 M) (inversionMap ρ1 M) (inversionMap_comp_inversionMap M hρ) (inversionMap_comp_inversionMap M hρ)

def shearEquiv : GroupCoordinateRing k L1 r ≃ₐ[k] GroupCoordinateRing k L1 r :=
  AlgEquiv.ofAlgHom (shearMap ρ1 M) ((inversionMap ρ1 M).comp ((shearMap ρ1 M).comp (inversionMap ρ1 M)))
    (by
      refine AlgHom.ext fun a => ?_
      have := DFunLike.congr_fun (shearMap_comp_inversionMap_sq M hρ) a
      simpa using this)
    (by
      refine AlgHom.ext fun a => ?_
      have e1 := DFunLike.congr_fun (inversionMap_comp_inversionMap M hρ) a
      have e2 := DFunLike.congr_fun (shearMap_comp_inversionMap_sq M hρ) (inversionMap ρ1 M a)
      simp only [AlgHom.comp_apply, AlgHom.id_apply] at e1 e2 ⊢
      calc inversionMap ρ1 M (shearMap ρ1 M (inversionMap ρ1 M (shearMap ρ1 M a)))
          = inversionMap ρ1 M (shearMap ρ1 M (inversionMap ρ1 M (shearMap ρ1 M (inversionMap ρ1 M (inversionMap ρ1 M a))))) := by rw [e1]
        _ = inversionMap ρ1 M (inversionMap ρ1 M a) := by rw [e2]
        _ = a := e1)

theorem shearEquiv_apply (a : GroupCoordinateRing k L1 r) : shearEquiv M hρ a = shearMap ρ1 M a := rfl
theorem inversionEquiv_apply (a : GroupCoordinateRing k L1 r) : inversionEquiv M hρ a = inversionMap ρ1 M a := rfl

end

end Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms
