import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators

namespace Desingularization.WeakFactorization.LeadingMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (X : ToricChart k K)

theorem monomial_add (a b : Fin X.dim → ℤ) : X.monomial (a + b) = X.monomial a * X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem monomial_ne_zero (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  simp only [ToricChart.monomial]
  exact Units.ne_zero _

theorem weight_add (a b : Fin X.dim → ℤ) : X.weight (a + b) = X.weight a + X.weight b := by
  simp only [ToricChart.weight, map_add]

theorem weight_sub (a b : Fin X.dim → ℤ) : X.weight (a - b) = X.weight a - X.weight b := by
  simp only [ToricChart.weight, map_sub]

theorem weight_zsmul (z : ℤ) (a : Fin X.dim → ℤ) : X.weight (z • a) = z * X.weight a := by
  simp only [ToricChart.weight, map_zsmul, smul_eq_mul]

theorem weight_zero : X.weight 0 = 0 := by
  simp only [ToricChart.weight, map_zero]

theorem weight_sum {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) :
    X.weight (∑ t ∈ s, f t) = ∑ t ∈ s, X.weight (f t) := by
  simp only [ToricChart.weight, map_sum]

theorem weight_variable (j : Fin X.dim) : X.weight (variableExponent X j) = X.coordWeight j := by
  have h : ∀ a : Fin X.dim → ℤ, X.weight a = ∑ i, X.coordWeight i * a i := fun _ => rfl
  rw [h]
  simp [variableExponent, Pi.single_apply]

theorem variable_mem_exponentMonoid (j : Fin X.dim) : variableExponent X j ∈ X.exponentCone := by
  intro i _
  simp only [variableExponent, Pi.single_apply]
  split_ifs <;> norm_num

def weightShift (c : ℤ → Fin X.dim → ℤ) (w : ℤ) (m : Fin X.dim → ℤ) : Fin X.dim → ℤ := m + c (w - X.weight m) - c w

theorem weight_weightShift {c : ℤ → Fin X.dim → ℤ} (hc : ∀ l, X.weight (c l) = l) (w : ℤ) (m : Fin X.dim → ℤ) :
    X.weight (weightShift X c w m) = 0 := by
  simp only [weightShift, weight_sub, weight_add, hc]
  ring

end

theorem nonneg_of_neg_lt_mul {N : ℕ} (hN : 0 < N) {x : ℤ} (h : -(N : ℤ) < N * x) : 0 ≤ x := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  by_contra hx
  have hx' : x ≤ -1 := by omega
  nlinarith

section
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)

def scaledCoordinate (i : Fin T.numCoords) : (Fin X.dim → ℤ) →+ ℤ where
  toFun y := T.coordShifted i ((N : ℤ) • y - X.weight y • T.weightMap)
  map_zero' := by simp [weight_zero]
  map_add' a b := by
    simp only [smul_add, weight_add, add_smul]
    rw [show (N : ℤ) • a + (N : ℤ) • b - (X.weight a • T.weightMap + X.weight b • T.weightMap) =
      ((N : ℤ) • a - X.weight a • T.weightMap) + ((N : ℤ) • b - X.weight b • T.weightMap) by abel]
    exact map_add _ _ _

theorem scaledCoordinate_apply (i : Fin T.numCoords) (y : Fin X.dim → ℤ) : scaledCoordinate T i y = T.coordShifted i ((N : ℤ) • y - X.weight y • T.weightMap) := rfl

theorem scaledCoordinate_of_weight_zero (i : Fin T.numCoords) {z : Fin X.dim → ℤ} (hz : X.weight z = 0) : scaledCoordinate T i z = N * T.coordShifted i z := by
  rw [scaledCoordinate_apply, hz, zero_smul, sub_zero, map_zsmul, smul_eq_mul]

theorem parameterExponent_eq_div (i : Fin T.numCoords) (y : Fin X.dim → ℤ) : T.coordinateExponent i y = (scaledCoordinate T i y : ℚ) / N := rfl

theorem scaledCoordinate_nonneg_of_mem_exponentMonoid (i : Fin T.numCoords) {e : Fin X.dim → ℤ} (he : e ∈ X.exponentCone) : 0 ≤ scaledCoordinate T i e := by
  rw [scaledCoordinate_apply]
  exact (T.third_condition e he).1 i

theorem parameterExponent_le_iff (hN : 0 < N) (i : Fin T.numCoords) (a b : Fin X.dim → ℤ) :
    T.coordinateExponent i a ≤ T.coordinateExponent i b ↔ scaledCoordinate T i a ≤ scaledCoordinate T i b := by
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  rw [parameterExponent_eq_div, parameterExponent_eq_div, div_le_div_iff_of_pos_right hN', Int.cast_le]

theorem mem_cone_of_nonneg {z : Fin X.dim → ℤ} (hz : X.weight z = 0) (hx : ∀ i, 0 ≤ T.coordShifted i z) (hu : ∀ j : T.UnitIndex, 0 ≤ z j) :
    z ∈ T.exponentSet := by
  refine ⟨hz, hx, fun j => ?_⟩
  rw [T.unit_exponent j z hz]
  exact hu j

theorem exponentMonoid_unit_coordinate_nonneg {m : Fin X.dim → ℤ} (hm : m ∈ X.exponentCone) (j : T.UnitIndex) : 0 ≤ m j := by
  exact hm j (T.toToricBasis.4 j j.2).2

variable {T}

theorem scaledCoordinate_family_nonneg (cf : CoefficientFamily T) (hN : 0 < N) (l : ℤ) (i : Fin T.numCoords) : 0 ≤ scaledCoordinate T i (cf.coefficient l) := by
  have h := cf.4 l i
  rw [parameterExponent_eq_div] at h
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  have h' : (0 : ℚ) ≤ scaledCoordinate T i (cf.coefficient l) := by
    have := mul_nonneg h hN'.le
    rwa [div_mul_cancel₀ _ hN'.ne'] at this
  exact_mod_cast h'

theorem scaledCoordinate_family_lt (cf : CoefficientFamily T) (hN : 0 < N) (hlt : ∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) (l : ℤ) (i : Fin T.numCoords) :
    scaledCoordinate T i (cf.coefficient l) < N := by
  have h := hlt l i
  rw [parameterExponent_eq_div] at h
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  rw [div_lt_one hN'] at h
  exact_mod_cast h

theorem weightShift_apply_unit (cf : CoefficientFamily T) (w : ℤ) (m : Fin X.dim → ℤ) (j : T.UnitIndex) : weightShift X cf.coefficient w m j = m j := by
  simp only [weightShift, Pi.add_apply, Pi.sub_apply]
  rw [cf.3 (w - X.weight m) j j.2, cf.3 w j j.2]
  ring

theorem scaledCoordinate_weightShift (cf : CoefficientFamily T) (w : ℤ) (m : Fin X.dim → ℤ) (i : Fin T.numCoords) :
    scaledCoordinate T i (weightShift X cf.coefficient w m) = scaledCoordinate T i m + scaledCoordinate T i (cf.coefficient (w - X.weight m)) - scaledCoordinate T i (cf.coefficient w) := by
  simp only [weightShift, map_add, map_sub]

theorem weightShift_mem_cone (cf : CoefficientFamily T) (hN : 0 < N) (hlt : ∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) (w : ℤ) {m : Fin X.dim → ℤ}
    (hm : m ∈ X.exponentCone) : weightShift X cf.coefficient w m ∈ T.exponentSet := by
  have hz : X.weight (weightShift X cf.coefficient w m) = 0 := weight_weightShift X cf.2 w m
  refine mem_cone_of_nonneg T hz (fun i => ?_) (fun j => ?_)
  · apply nonneg_of_neg_lt_mul hN
    rw [← scaledCoordinate_of_weight_zero T i hz, scaledCoordinate_weightShift]
    have h1 := scaledCoordinate_nonneg_of_mem_exponentMonoid T i hm
    have h2 := scaledCoordinate_family_nonneg cf hN (w - X.weight m) i
    have h3 := scaledCoordinate_family_lt cf hN hlt w i
    linarith
  · rw [weightShift_apply_unit]
    exact exponentMonoid_unit_coordinate_nonneg T hm j

theorem weightShift_sub_mem_cone (cf : CoefficientFamily T) (hN : 0 < N) (hlt : ∀ l i, T.coordinateExponent i (cf.coefficient l) < 1) (w : ℤ) {m m' : Fin X.dim → ℤ}
    (hQ : ∀ i, scaledCoordinate T i m' ≤ scaledCoordinate T i m) (hF : ∀ j : T.UnitIndex, m' j ≤ m j) : weightShift X cf.coefficient w m - weightShift X cf.coefficient w m' ∈ T.exponentSet := by
  have hz : X.weight (weightShift X cf.coefficient w m - weightShift X cf.coefficient w m') = 0 := by
    rw [weight_sub, weight_weightShift X cf.2, weight_weightShift X cf.2, sub_zero]
  refine mem_cone_of_nonneg T hz (fun i => ?_) (fun j => ?_)
  · apply nonneg_of_neg_lt_mul hN
    rw [← scaledCoordinate_of_weight_zero T i hz, map_sub, scaledCoordinate_weightShift, scaledCoordinate_weightShift]
    have h1 := hQ i
    have h2 := scaledCoordinate_family_nonneg cf hN (w - X.weight m) i
    have h3 := scaledCoordinate_family_lt cf hN hlt (w - X.weight m') i
    linarith
  · rw [Pi.sub_apply, weightShift_apply_unit, weightShift_apply_unit]
    exact sub_nonneg.mpr (hF j)

end

end Desingularization.WeakFactorization.LeadingMonomials
