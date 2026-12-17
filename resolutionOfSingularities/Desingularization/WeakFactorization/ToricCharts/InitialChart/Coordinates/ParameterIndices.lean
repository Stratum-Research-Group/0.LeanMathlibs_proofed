import Desingularization.WeakFactorization.ToricCharts.InitialChart.Coordinates.CoordinateSetup
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricCharts.InitialChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
open scoped Classical

noncomputable section

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

namespace Coordinates
variable {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (S : Coordinates C R D)

abbrev ParameterIndex := {i : Fin S.parameterRank // ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (S.parameterVector i))}
abbrev InvertedIndex := {i : Fin S.parameterRank // _root_.Desingularization.LogRegularModels.IsUnitIn R (C.monomial (S.parameterVector i))}
abbrev FreeIndex := S.InvertedIndex ⊕ Fin S.freeRank

def basisVector : S.ParameterIndex ⊕ S.torusPoint.freeCoords ⊕ S.FreeIndex → (Fin C.dim → ℤ)
  | .inl i => S.parameterVector i.1
  | .inr (.inl j) => S.torusPoint.freeGenerator j.1
  | .inr (.inr (.inl i)) => S.parameterVector i.1
  | .inr (.inr (.inr l)) => S.freeVector l

def dualCoordinate : S.ParameterIndex ⊕ S.torusPoint.freeCoords ⊕ S.FreeIndex → ((Fin C.dim → ℤ) →+ ℤ)
  | .inl i => S.parameterCoordinate i.1
  | .inr (.inl j) => S.unitCoordinate j.1
  | .inr (.inr (.inl i)) => S.parameterCoordinate i.1
  | .inr (.inr (.inr l)) => S.freeCoordinate l

theorem parameterIndex_ne_invertedIndex (i : S.ParameterIndex) (i' : S.InvertedIndex) : i.1 ≠ i'.1 := by
  intro h
  apply i.2
  rw [h]
  exact i'.2
theorem invertedIndex_ne_parameterIndex (i : S.ParameterIndex) (i' : S.InvertedIndex) : i'.1 ≠ i.1 := by
  intro h
  exact S.parameterIndex_ne_invertedIndex i i' h.symm

theorem weight_basisVector (s : S.ParameterIndex ⊕ S.torusPoint.freeCoords ⊕ S.FreeIndex) : C.weight (S.basisVector s) = 0 := by
  rcases s with i | j | i | l
  · exact S.weight_parameterVector _
  · exact (S.torusPoint.freeGenerator_spec j.1 j.2).1
  · exact S.weight_parameterVector _
  · exact S.weight_freeVector _

theorem dualCoordinate_basisVector (s s' : S.ParameterIndex ⊕ S.torusPoint.freeCoords ⊕ S.FreeIndex) : S.dualCoordinate s (S.basisVector s') = if s = s' then 1 else 0 := by
  rcases s with i | j | i | l
  · rcases s' with i' | j' | i' | l'
    · simp only [dualCoordinate, basisVector, S.parameterCoordinate_parameterVector, Sum.inl.injEq]
      exact if_congr Subtype.ext_iff.symm rfl rfl
    · simp [dualCoordinate, basisVector, S.parameterCoordinate_unitVector _ j'.2]
    · simp [dualCoordinate, basisVector, S.parameterCoordinate_parameterVector, S.parameterIndex_ne_invertedIndex i i']
    · simp [dualCoordinate, basisVector, S.parameterCoordinate_freeVector]
  · rcases s' with i' | j' | i' | l'
    · simp [dualCoordinate, basisVector, S.unitCoordinate_parameterVector j.2]
    · simp only [dualCoordinate, basisVector, S.unitCoordinate_unitVector j'.2 j.2, Sum.inr.injEq, Sum.inl.injEq]
      exact if_congr ⟨fun h => Subtype.ext h.symm, fun h => h ▸ rfl⟩ rfl rfl
    · simp [dualCoordinate, basisVector, S.unitCoordinate_parameterVector j.2]
    · simp [dualCoordinate, basisVector, S.unitCoordinate_freeVector j.2]
  · rcases s' with i' | j' | i' | l'
    · simp [dualCoordinate, basisVector, S.parameterCoordinate_parameterVector, S.invertedIndex_ne_parameterIndex i' i]
    · simp [dualCoordinate, basisVector, S.parameterCoordinate_unitVector _ j'.2]
    · simp only [dualCoordinate, basisVector, S.parameterCoordinate_parameterVector, Sum.inr.injEq, Sum.inl.injEq]
      exact if_congr Subtype.ext_iff.symm rfl rfl
    · simp [dualCoordinate, basisVector, S.parameterCoordinate_freeVector]
  · rcases s' with i' | j' | i' | l'
    · simp [dualCoordinate, basisVector, S.freeCoordinate_parameterVector]
    · simp [dualCoordinate, basisVector, S.freeCoordinate_unitVector _ j'.2]
    · simp [dualCoordinate, basisVector, S.freeCoordinate_parameterVector]
    · simp only [dualCoordinate, basisVector, S.freeCoordinate_freeVector, Sum.inr.injEq]

theorem eq_sum_dualCoordinate_smul {m : Fin C.dim → ℤ} (hm : C.weight m = 0) : m = ∑ s, S.dualCoordinate s m • S.basisVector s := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [dualCoordinate, basisVector]
  have h1 := Fintype.sum_subtype_add_sum_subtype (fun i => LogRegularModels.IsUnitIn R (C.monomial (S.parameterVector i)))
    (fun i => S.parameterCoordinate i m • S.parameterVector i)
  have h2 : ∑ j : S.torusPoint.freeCoords, S.unitCoordinate j.1 m • S.torusPoint.freeGenerator j.1 =
      ∑ j ∈ S.torusPoint.freeCoords, m j • S.torusPoint.freeGenerator j := by
    rw [← Finset.sum_coe_sort S.torusPoint.freeCoords]
    exact Finset.sum_congr rfl fun j _ => by rw [S.unitCoordinate_apply j.1 hm]
  rw [h2]
  conv_lhs => rw [S.eq_sum_of_weight_zero hm, ← h1]
  abel

def parameterIndexEquiv : Fin (Fintype.card S.ParameterIndex) ≃ S.ParameterIndex := (Fintype.equivFin _).symm
def freeIndexEquiv : Fin (Fintype.card S.FreeIndex) ≃ S.FreeIndex := (Fintype.equivFin _).symm
def indexEquiv : Fin (Fintype.card S.ParameterIndex) ⊕ S.torusPoint.freeCoords ⊕ Fin (Fintype.card S.FreeIndex) ≃ S.ParameterIndex ⊕ S.torusPoint.freeCoords ⊕ S.FreeIndex :=
  Equiv.sumCongr S.parameterIndexEquiv (Equiv.sumCongr (Equiv.refl _) S.freeIndexEquiv)

def toricBasis : _root_.Desingularization.WeakFactorization.ToricTowers.ToricBasis C where
  numCoords := Fintype.card S.ParameterIndex
  numExtra := Fintype.card S.FreeIndex
  UnitIndex := S.torusPoint.freeCoords
  finite_index j hj := S.torusPoint.freeCoords_range j hj
  exponentVectors t := S.basisVector (S.indexEquiv t)
  coefficients t := (S.dualCoordinate (S.indexEquiv t)).toIntLinearMap
  mem_maximal t := S.weight_basisVector _
  dual t t' := by
    show S.dualCoordinate (S.indexEquiv t) (S.basisVector (S.indexEquiv t')) = _
    rw [S.dualCoordinate_basisVector]; exact if_congr S.indexEquiv.injective.eq_iff rfl rfl
  span m hm := by
    conv_lhs => rw [S.eq_sum_dualCoordinate_smul hm]
    exact (Equiv.sum_comp S.indexEquiv (fun s => S.dualCoordinate s m • S.basisVector s)).symm

theorem toricBasis_parameter_eq (i : Fin S.toricBasis.numCoords) : S.toricBasis.coordinate i = C.monomial (S.parameterVector (S.parameterIndexEquiv i).1) := rfl
theorem toricBasis_unit_eq (j : S.toricBasis.UnitIndex) : S.toricBasis.unit j = C.monomial (S.torusPoint.freeGenerator j.1) := rfl
theorem toricBasis_parameterExponent_eq (i : Fin S.toricBasis.numCoords) (m : Fin C.dim → ℤ) : S.toricBasis.coordShifted i m = S.parameterCoordinate (S.parameterIndexEquiv i).1 m := rfl
theorem toricBasis_unitExponent_eq (j : S.toricBasis.UnitIndex) (m : Fin C.dim → ℤ) : S.toricBasis.unitShifted j m = S.unitCoordinate j.1 m := rfl

theorem parameterCoordinate_sum_nsmul_parameterVector (i : Fin S.parameterRank) (t : Fin S.parameterRank → ℕ) : S.parameterCoordinate i (∑ i', t i' • S.parameterVector i') = t i := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_nsmul, S.parameterCoordinate_parameterVector, if_pos rfl, nsmul_eq_mul, mul_one]
  · intro b _ hb
    rw [map_nsmul, S.parameterCoordinate_parameterVector, if_neg (Ne.symm hb), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sum_nsmul_parameterVector_apply_unit (t : Fin S.parameterRank → ℕ) {j : Fin C.dim} (hj : j ∈ S.torusPoint.freeCoords) : (∑ i', t i' • S.parameterVector i') j = 0 := by
  exact S.torusPoint.faceMonoid_apply_freeCoords _
    (sum_mem fun i' _ => nsmul_mem (S.parameterVector_mem_monoid i') _) j hj

theorem weight_sum_nsmul_parameterVector (t : Fin S.parameterRank → ℕ) : C.weight (∑ i', t i' • S.parameterVector i') = 0 := by
  exact S.torusPoint.weight_eq_zero_of_mem _ (sum_mem fun i' _ => nsmul_mem (S.parameterVector_mem_monoid i') _)

theorem monomial_mem_of_nonneg (hA : C.adjoinMonomials (positiveCone S.torusPoint : Set (Fin C.dim → ℤ)) ≤ R) {m : Fin C.dim → ℤ} (hm : C.weight m = 0)
    (hx : ∀ i : S.ParameterIndex, 0 ≤ S.parameterCoordinate i.1 m) (hu : ∀ j ∈ S.torusPoint.freeCoords, 0 ≤ m j) : C.monomial m ∈ R := by
  classical
  let t : Fin S.parameterRank → ℕ := fun i =>
    if LogRegularModels.IsUnitIn R (C.monomial (S.parameterVector i)) then (-(S.parameterCoordinate i m)).toNat else 0
  let b : Fin C.dim → ℤ := ∑ i', t i' • S.parameterVector i'
  have hwa : C.weight (m + b) = 0 := by
    rw [weight_add, hm, S.weight_sum_nsmul_parameterVector, add_zero]
  have hpos : m + b ∈ positiveCone S.torusPoint := by
    rw [S.mem_positiveCone_iff hwa]
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · rw [map_add, S.parameterCoordinate_sum_nsmul_parameterVector]
      by_cases hui : LogRegularModels.IsUnitIn R (C.monomial (S.parameterVector i))
      · simp only [t, if_pos hui]
        omega
      · simp only [t, if_neg hui, Nat.cast_zero, add_zero]
        exact hx ⟨i, hui⟩
    · rw [Pi.add_apply, show b j = 0 from S.sum_nsmul_parameterVector_apply_unit t hj, add_zero]
      exact hu j hj
  have hmb : C.monomial (m + b) ∈ R := monomial_mem_of_mem_positiveCone S.torusPoint hA hpos
  have hnb : C.monomial (-b) ∈ R := by
    simp only [b]
    rw [← Finset.sum_neg_distrib, monomial_sum]
    refine prod_mem fun i _ => ?_
    rw [← smul_neg, monomial_nsmul, monomial_neg]
    by_cases hui : LogRegularModels.IsUnitIn R (C.monomial (S.parameterVector i))
    · exact pow_mem hui.2.2 _
    · simp only [t, if_neg hui, pow_zero]
      exact one_mem R
  have hsplit : m = (m + b) + -b := by abel
  rw [hsplit, monomial_add]
  exact mul_mem hmb hnb

end Coordinates

end

end Desingularization.WeakFactorization.ToricCharts.InitialChart
