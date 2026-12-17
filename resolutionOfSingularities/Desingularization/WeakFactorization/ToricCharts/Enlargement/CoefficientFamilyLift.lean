import Desingularization.WeakFactorization.ToricTowers.Persistence.Persistence
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

end Desingularization.WeakFactorization.ToricTowers

namespace Desingularization.WeakFactorization.ToricCharts.Enlargement
open Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
universe u
open Persistence
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma monomial_zero (X : ToricChart k K) : X.monomial 0 = 1 := by
  simp [ToricChart.monomial]

lemma monomial_sum (X : ToricChart k K) {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) :
    X.monomial (∑ i ∈ s, f i) = ∏ i ∈ s, X.monomial (f i) := by
  simp [ToricChart.monomial, ofAdd_sum, map_prod, Units.coe_prod]

lemma monomial_nsmul (X : ToricChart k K) (n : ℕ) (a : Fin X.dim → ℤ) : X.monomial (n • a) = X.monomial a ^ n := by
  simp only [ToricChart.monomial]
  rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

lemma weight_add (X : ToricChart k K) (a b : Fin X.dim → ℤ) : X.weight (a + b) = X.weight a + X.weight b := by
  simp [ToricChart.weight, map_add]

lemma weight_neg (X : ToricChart k K) (a : Fin X.dim → ℤ) : X.weight (-a) = -X.weight a := by
  simp [ToricChart.weight, map_neg]

lemma weight_zero (X : ToricChart k K) : X.weight 0 = 0 := by
  simp [ToricChart.weight]

lemma weight_nsmul (X : ToricChart k K) (n : ℕ) (a : Fin X.dim → ℤ) : X.weight (n • a) = n * X.weight a := by
  simp only [ToricChart.weight]
  rw [map_nsmul, nsmul_eq_mul]

lemma weight_sum (X : ToricChart k K) {ι : Type*} (s : Finset ι) (f : ι → Fin X.dim → ℤ) :
    X.weight (∑ i ∈ s, f i) = ∑ i ∈ s, X.weight (f i) := by
  simp [ToricChart.weight, map_sum]

lemma mem_exponentSet_of_le {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R R' : Subalgebra k K} {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : _root_.Desingularization.WeakFactorization.ToricTowers.ToricChartData X N sg R D) (T' : _root_.Desingularization.WeakFactorization.ToricTowers.ToricChartData X N sg R' D') (hC : _root_.Desingularization.WeakFactorization.ToricTowers.GoodChart X) (hRR : R ≤ R')
    {m : Fin X.dim → ℤ} (hm : m ∈ T.exponentSet) : m ∈ T'.exponentSet := by
  have h0 : X.weight m = 0 := hm.1
  have h1 : X.monomial m ∈ R := ((hC.2.2 N sg R D T).2.2.2 m h0).2 hm
  exact ((hC.2.2 N sg R' D' T').2.2.2 m h0).1 (hRR h1)

end Desingularization.WeakFactorization.ToricCharts.Enlargement

namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization
universe u

open Persistence Desingularization.WeakFactorization.ToricCharts.Enlargement in
theorem coefficientFamilyLift' (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.CoefficientFamilyLift k := by
  intro K _ _ X N sg R R' D D' T T' hC hN hD hU cf
  have hRR : R ≤ R' := hD.1
  have hwc : ∀ l, X.weight (cf.coefficient l) = l := cf.weight
  have wsub : ∀ a b : Fin X.dim → ℤ, X.weight (a - b) = X.weight a - X.weight b := by
    intro a b; simp [ToricChart.weight, map_sub]
  have wzs : ∀ (z : ℤ) (a : Fin X.dim → ℤ), X.weight (z • a) = z * X.weight a := by
    intro z a; simp only [ToricChart.weight]; rw [map_zsmul, smul_eq_mul]
  have memT : ∀ v : Fin X.dim → ℤ, v ∈ T.exponentSet ↔
      (X.weight v = 0 ∧ (∀ i, 0 ≤ T.coordShifted i v) ∧ ∀ j, 0 ≤ T.unitShifted j v) := fun v => Iff.rfl
  have memT' : ∀ v : Fin X.dim → ℤ, v ∈ T'.exponentSet ↔
      (X.weight v = 0 ∧ (∀ i, 0 ≤ T'.coordShifted i v) ∧ ∀ j, 0 ≤ T'.unitShifted j v) := fun v => Iff.rfl
  have lift : ∀ v : Fin X.dim → ℤ, v ∈ T.exponentSet → ∀ i, 0 ≤ T'.coordShifted i v := fun v hv i =>
    ((memT' v).1 (Desingularization.WeakFactorization.ToricCharts.Enlargement.mem_exponentSet_of_le
      T T' hC hRR hv)).2.1 i
  have zero : ∀ v : Fin X.dim → ℤ, X.weight v = 0 → (∀ i, T.coordShifted i v = 0) →
      (∀ j, T.unitShifted j v = 0) → ∀ i, T'.coordShifted i v = 0 := by
    intro v hw hc hu i
    have h1 := lift v ((memT v).2 ⟨hw, fun i => (hc i).ge, fun j => (hu j).ge⟩) i
    have h2 := lift (-v) ((memT (-v)).2 ⟨by rw [Desingularization.WeakFactorization.ToricCharts.Enlargement.weight_neg, hw, neg_zero],
      fun i => by rw [map_neg, hc i, neg_zero], fun j => by rw [map_neg, hu j, neg_zero]⟩) i
    rw [map_neg] at h2
    omega
  have key : ∀ a b x : ℤ, 0 < sg * a → 0 < sg * b → 0 ≤ a * x → b * x ≤ 0 → x = 0 := by
    intro a b x ha hb h1 h2
    rcases lt_trichotomy sg 0 with hs | hs | hs
    · have ha' : a < 0 := by nlinarith
      have hb' : b < 0 := by nlinarith
      have hx1 : x ≤ 0 := by nlinarith
      have hx2 : 0 ≤ x := by nlinarith
      omega
    · simp [hs] at ha
    · have ha' : 0 < a := by nlinarith
      have hb' : 0 < b := by nlinarith
      have hx1 : 0 ≤ x := by nlinarith
      have hx2 : x ≤ 0 := by nlinarith
      omega
  have hA : ∀ i, T'.coordShifted i T.weightMap = T'.coordShifted i T'.weightMap := by
    intro i
    obtain ⟨e, he, hse, hec, heu⟩ := T.third_condition_strong
    obtain ⟨e', he', hse', hec', heu'⟩ := T'.third_condition_strong
    have hwT : X.weight T.weightMap = N := T.weightMap_spec
    have h0 := zero ((N : ℤ) • e - X.weight e • T.weightMap)
      (by rw [wsub, wzs, wzs, hwT]; ring) hec heu i
    have h1 := (T'.third_condition e he).1 i
    have hB := lift ((N : ℤ) • e' - X.weight e' • T.weightMap)
      ((memT _).2 ⟨by rw [wsub, wzs, wzs, hwT]; ring, (T.third_condition e' he').1,
        (T.third_condition e' he').2⟩) i
    have h2 := hec' i
    simp only [map_sub, map_zsmul, smul_eq_mul] at h0 h1 h2 hB
    have hx := key (X.weight e) (X.weight e')
      (T'.coordShifted i T.weightMap - T'.coordShifted i T'.weightMap) hse hse'
      (by linarith) (by linarith)
    linarith
  refine ⟨{ coefficient := cf.coefficient, weight := cf.weight, marked := ?_, order := ?_, periodic := ?_ }, rfl⟩
  · intro l j hj
    exact cf.marked l j (hU hj)
  · intro l i
    have hwu : X.weight ((N : ℤ) • cf.coefficient l - l • T.weightMap) = 0 := by
      rw [wsub, wzs, wzs, hwc, T.weightMap_spec]; ring
    have hu : ∀ i', 0 ≤ T.coordShifted i' ((N : ℤ) • cf.coefficient l - l • T.weightMap) := by
      intro i'
      have h := cf.order l i'
      simp only [ToricChartData.coordinateExponent, hwc] at h
      by_contra hneg
      replace hneg := not_le.1 hneg
      have hlt : ((T.coordShifted i' ((N : ℤ) • cf.coefficient l - l • T.weightMap) : ℤ) : ℚ) / (N : ℚ) < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hneg) (by exact_mod_cast hN)
      linarith
    have hmem : (N : ℤ) • cf.coefficient l - l • T.weightMap ∈ T.exponentSet := by
      refine (memT _).2 ⟨hwu, hu, fun j => ?_⟩
      rw [T.unit_exponent j ((N : ℤ) • cf.coefficient l - l • T.weightMap) hwu]
      simp [cf.marked l j j.2, T.weightMap_finite j j.2]
    have h' := lift _ hmem i
    simp only [ToricChartData.coordinateExponent, hwc]
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    simp only [map_sub, map_zsmul, smul_eq_mul] at h' ⊢
    rw [← hA i]
    exact_mod_cast h'
  · intro l i
    have hd0 : X.weight (cf.coefficient (l + N) - cf.coefficient l - T.weightMap) = 0 := by
      rw [wsub, wsub, hwc, hwc, T.weightMap_spec]; ring
    have hd0' : X.weight (cf.coefficient (l + N) - cf.coefficient l - T'.weightMap) = 0 := by
      rw [wsub, wsub, hwc, hwc, T'.weightMap_spec]; ring
    have hc : ∀ i', T.coordShifted i' (cf.coefficient (l + N) - cf.coefficient l - T.weightMap) = 0 := by
      intro i'
      have h := cf.periodic l i'
      simp only [ToricChartData.coordinateExponent, hd0, zero_smul, sub_zero, map_zsmul, smul_eq_mul] at h
      rcases div_eq_zero_iff.1 h with h | h
      · rcases mul_eq_zero.1 (Int.cast_eq_zero.1 h) with h | h
        · omega
        · exact h
      · have : N = 0 := by exact_mod_cast h
        omega
    have hu : ∀ j, T.unitShifted j (cf.coefficient (l + N) - cf.coefficient l - T.weightMap) = 0 := by
      intro j
      rw [T.unit_exponent j _ hd0]
      simp [cf.marked (l + N) j j.2, cf.marked l j j.2, T.weightMap_finite j j.2]
    have hz := zero _ hd0 hc hu i
    simp only [ToricChartData.coordinateExponent, hd0', zero_smul, sub_zero, map_zsmul, smul_eq_mul, map_sub] at hz ⊢
    rw [← hA i, hz]
    simp

end Desingularization.WeakFactorization.ToricTowers
