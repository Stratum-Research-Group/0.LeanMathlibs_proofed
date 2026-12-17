import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebras
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusLocalizations
open CategoryTheory MvPolynomial AlgebraicGeometry

universe u

section

variable (p : ℕ) [Fact p.Prime] (R : ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_unitLocusVariable : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable.{u} p R) := IsUnit.of_mul_eq_one _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable_mul_inv p R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_localizedGenerator_last : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator.{u} p R (Sum.inl (Fin.last R))) :=
  IsUnit.of_mul_eq_one _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable_mul_inv p R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus_generator (j : Fin (R + 1) ⊕ Fin 2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus.{u} p R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebraGenerator p (R + 1) j) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages p R j :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebraLift_generator _ _ _ _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization_generator (j : Fin R ⊕ Fin 2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization.{u} p R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebraGenerator p R j) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationImages p R j :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebraLift_generator _ _ _ _ _ _

set_option synthInstance.maxHeartbeats 160000 in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.LastVariableLocalization.{u} p R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R :=
  IsLocalization.Away.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable.{u} p R) (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus.{u} p R) (by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus_generator]; simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages] using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_unitLocusVariable p R)

set_option synthInstance.maxHeartbeats 160000 in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.LastVariableLocalization.{u} p R :=
  IsLocalization.Away.lift (Polynomial.X : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R))
    (g := Polynomial.eval₂RingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator p R (Sum.inl (Fin.last R)))) (by
      simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isUnit_localizedGenerator_last p R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_algebraMap (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p (R + 1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus p R (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.LastVariableLocalization.{u} p R) a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus p R a :=
  IsLocalization.Away.lift_eq _ _ a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap_polynomial (q : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization p R (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) q) =
      Polynomial.eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator p R (Sum.inl (Fin.last R))) q :=
  IsLocalization.Away.lift_eq _ _ q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_localizedGenerator (j : Fin (R + 1) ⊕ Fin 2) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus.{u} p R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator p R j) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages p R j := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus_generator]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_lastVariableInv_mul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus.{u} p R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariableInv p R) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable p R = 1 := by
  have h := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable_mul_inv p R)
  rw [map_mul, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_localizedGenerator] at h
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages, mul_comm] using h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_variable : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization.{u} p R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable p R) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator p R (Sum.inl (Fin.last R)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap_polynomial]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization.{u} p R (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization p R a := by
  rw [IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap_polynomial]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_variableInv_mul : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization.{u} p R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariableInv p R) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator p R (Sum.inl (Fin.last R)) = 1 := by
  have h := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable_mul_inv p R)
  rw [map_mul, map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_variable] at h
  rw [mul_comm]; exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_comp_inverse : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus.{u} p R).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization p R) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)))
  apply Polynomial.ringHom_ext
  · intro a
    have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus.{u} p R).comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization p R).comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R)))) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebra_ringHom_ext
      intro j
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization_generator]
      rcases j with j | k
      · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationImages, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_localizedGenerator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages]
      · fin_cases k
        · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_lastVariableInv_mul p R
          simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationImages, Sum.elim_inr, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_mul,
            _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_localizedGenerator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages]
          linear_combination (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebraGenerator p R (Sum.inr 0))) * h
        · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable_mul_inv p R
          simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationImages, Sum.elim_inr, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_localizedGenerator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages, Sum.elim_inl, Fin.lastCases_last]
          linear_combination (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebraGenerator p R (Sum.inr 1))) * h
    have h2 := congrArg (fun f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R => f a) this
    simp only [RingHom.comp_apply] at h2 ⊢
    rw [show (Polynomial.C a) = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) a by
        rw [Polynomial.algebraMap_eq],
      ← IsScalarTower.algebraMap_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R) (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p R)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R), h2]
    rfl
  · simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusVariable, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_variable, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_localizedGenerator]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_comp_inverse : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization.{u} p R).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus p R) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable.{u} p R))
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeAlgebra_ringHom_ext
  intro j
  simp only [RingHom.comp_apply, RingHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus_generator]
  rcases j with i | k
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages, Sum.elim_inl, Fin.lastCases_last]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_variable]
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages, Sum.elim_inl, Fin.lastCases_castSucc]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization_generator]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationImages]
  · fin_cases k
    · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable_mul_inv p R
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages, Sum.elim_inr, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_mul,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_variable, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization_generator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationImages]
      linear_combination (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator p R (Sum.inr 0)) * h
    · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_variableInv_mul p R
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeImages, Sum.elim_inr, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.nodeToLastVariableLocalization_generator, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationImages]
      linear_combination (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.localizedGenerator p R (Sum.inr 1)) * h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isLocalization_extendedNodeToUnitLocus :
    letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus.{u} p R).toAlgebra
    IsLocalization.Away (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable.{u} p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R) := by
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus.{u} p R).toAlgebra
  let e0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.LastVariableLocalization.{u} p R ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R :=
    RingEquiv.ofRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_comp_inverse p R) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.unitLocusToLastLocalization_comp_inverse p R)
  let e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.LastVariableLocalization.{u} p R ≃ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NodeAlgebra.{u} p (R + 1)] _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusAlgebra.{u} p R :=
    AlgEquiv.ofRingEquiv (f := e0) (fun a => by exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastLocalizationToUnitLocus_algebraMap p R a)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable.{u} p R)) e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isOpenImmersion_spec_extendedNodeToUnitLocus :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus.{u} p R))) := by
  letI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.extendedNodeToUnitLocus.{u} p R).toAlgebra
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.isLocalization_extendedNodeToUnitLocus p R
  exact IsOpenImmersion.of_isLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.lastVariable.{u} p R)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.UnitLocusLocalizations
