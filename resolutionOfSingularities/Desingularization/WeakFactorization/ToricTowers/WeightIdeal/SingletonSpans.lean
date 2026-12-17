import Desingularization.WeakFactorization.ToricTowers.WeightIdeal.Anchors
import Desingularization.WeakFactorization.TorusChart.FirstBlowupChartIdeal
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.TorusChart.CenterTransversality SpanUnit MonomialSpan WeightIdeal

universe u

namespace WeightIdeal
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem monomial_nsmul (X : ToricChart k K) (n : ℕ) (m : Fin X.dim → ℤ) : X.monomial ((n : ℤ) • m) = X.monomial m ^ n := by
  rw [ToricChart.monomial, ToricChart.monomial, natCast_zsmul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem span_singleton_mul_subset {R : Subalgebra k K} {a a' c c' : K} (h1 : a ∈ _root_.Desingularization.LogRegularModels.spanIn R {a'}) (h2 : c ∈ _root_.Desingularization.LogRegularModels.spanIn R {c'}) :
    _root_.Desingularization.LogRegularModels.spanIn R {a * c} ⊆ _root_.Desingularization.LogRegularModels.spanIn R {a' * c'} := by
  have key : a * c ∈ (Submodule.span R {a' * c'} : Submodule R K) := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp h1
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp h2
    refine Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩
    simp only [Subalgebra.smul_def, Subalgebra.coe_mul]
    ring
  exact SetLike.coe_subset_coe.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr key)

theorem mem_span_singleton_of_span_eq {R : Subalgebra k K} {a a' : K} (h : _root_.Desingularization.LogRegularModels.spanIn R {a} = _root_.Desingularization.LogRegularModels.spanIn R {a'}) : a ∈ _root_.Desingularization.LogRegularModels.spanIn R {a'} := by
  rw [← h]
  exact Submodule.subset_span (Set.mem_singleton a)

theorem span_singleton_mul_eq {R : Subalgebra k K} {a a' c c' : K} (h1 : _root_.Desingularization.LogRegularModels.spanIn R {a} = _root_.Desingularization.LogRegularModels.spanIn R {a'})
    (h2 : _root_.Desingularization.LogRegularModels.spanIn R {c} = _root_.Desingularization.LogRegularModels.spanIn R {c'}) : _root_.Desingularization.LogRegularModels.spanIn R {a * c} = _root_.Desingularization.LogRegularModels.spanIn R {a' * c'} := by
  apply Set.Subset.antisymm
  · exact span_singleton_mul_subset (mem_span_singleton_of_span_eq h1) (mem_span_singleton_of_span_eq h2)
  · exact span_singleton_mul_subset (mem_span_singleton_of_span_eq h1.symm)
      (mem_span_singleton_of_span_eq h2.symm)

theorem span_singleton_pow_eq {R : Subalgebra k K} {a a' : K} (h : _root_.Desingularization.LogRegularModels.spanIn R {a} = _root_.Desingularization.LogRegularModels.spanIn R {a'}) (n : ℕ) :
    _root_.Desingularization.LogRegularModels.spanIn R {a ^ n} = _root_.Desingularization.LogRegularModels.spanIn R {a' ^ n} := by
  induction n with
  | zero => simp only [pow_zero]
  | succ n ih => rw [pow_succ, pow_succ]; exact span_singleton_mul_eq ih h

theorem span_singleton_unit_mul {R : Subalgebra k K} {u a : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R u) : _root_.Desingularization.LogRegularModels.spanIn R {u * a} = _root_.Desingularization.LogRegularModels.spanIn R {a} := by
  obtain ⟨huR, hu0, hinv⟩ := hu
  have hone : ∀ {x : K}, x ∈ R → x ∈ _root_.Desingularization.LogRegularModels.spanIn R {(1 : K)} := by
    intro x hx
    exact Submodule.mem_span_singleton.mpr ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩
  have hself : ∀ x : K, x ∈ _root_.Desingularization.LogRegularModels.spanIn R {x} :=
    fun x => Submodule.subset_span (Set.mem_singleton x)
  apply Set.Subset.antisymm
  · have := span_singleton_mul_subset (hone huR) (hself a)
    rwa [one_mul] at this
  · have := span_singleton_mul_subset (hone hinv) (hself (u * a))
    rwa [← mul_assoc, inv_mul_cancel₀ hu0, one_mul, one_mul] at this

variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

private theorem monomial_add_aux (C : ToricChart k K) (a b : Fin C.dim → ℤ) :
    C.monomial (a + b) = C.monomial a * C.monomial b := by
  rw [ToricChart.monomial, ToricChart.monomial, ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

theorem span_character_eq_of_same_weight (W : ToricChartData X N sg R D) (hCO : GoodChart X) (hN : 0 < N) {c c' : Fin X.dim → ℤ} {v : ℤ}
    (hw : X.weight c = v) (hw' : X.weight c' = v) (hm : W.Marked c) (hm' : W.Marked c')
    (hE : ∀ i, 0 ≤ W.coordShifted i ((N : ℤ) • c - v • W.weightMap) ∧ W.coordShifted i ((N : ℤ) • c - v • W.weightMap) < N)
    (hE' : ∀ i, 0 ≤ W.coordShifted i ((N : ℤ) • c' - v • W.weightMap) ∧ W.coordShifted i ((N : ℤ) • c' - v • W.weightMap) < N) :
    _root_.Desingularization.LogRegularModels.spanIn R {X.monomial c} = _root_.Desingularization.LogRegularModels.spanIn R {X.monomial c'} := by
  have hw0 : X.weight (c - c') = 0 := by
    rw [ToricChart.weight, map_sub, ← ToricChart.weight, ← ToricChart.weight, hw, hw', sub_self]
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hcs : ∀ i, W.coordShifted i (c - c') = 0 := by
    intro i
    have e : W.coordShifted i ((N : ℤ) • c - v • W.weightMap) - W.coordShifted i ((N : ℤ) • c' - v • W.weightMap)
        = (N : ℤ) * W.coordShifted i (c - c') := by
      simp only [map_sub, map_smul, smul_eq_mul]
      ring
    obtain ⟨h1, h2⟩ := hE i
    obtain ⟨h3, h4⟩ := hE' i
    have hx1 : (N : ℤ) * W.coordShifted i (c - c') < N * 1 := by linarith
    have hx2 : (N : ℤ) * (-1) < N * W.coordShifted i (c - c') := by linarith
    have := lt_of_mul_lt_mul_left hx1 hN'.le
    have := lt_of_mul_lt_mul_left hx2 hN'.le
    omega
  have hus : ∀ j, W.unitShifted j (c - c') = 0 := by
    intro j
    rw [W.unit_exponent j _ hw0, Pi.sub_apply, hm j j.2, hm' j j.2, sub_self]
  obtain ⟨-, -, hunit, -⟩ := hCO.2.2 N sg R D W
  have hu := hunit (c - c') hw0
  simp only [hcs, hus, zpow_zero, Finset.prod_const_one, mul_one, div_one] at hu
  rw [show X.monomial c = X.monomial (c - c') * X.monomial c' by
    rw [← monomial_add_aux, sub_add_cancel]]
  exact span_singleton_unit_mul hu

theorem span_monomial_neg_index_eq_kappa (W : ToricChartData X N sg R D) (hCO : GoodChart X) (hN : 0 < N) (cf : CoefficientFamily W)
    (hlt : ∀ l i, W.coordinateExponent i (cf.coefficient l) < 1) : _root_.Desingularization.LogRegularModels.spanIn R {X.monomial (cf.coefficient (-(N : ℤ)))} = _root_.Desingularization.LogRegularModels.spanIn R {X.monomial (-W.weightMap)} := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  refine span_character_eq_of_same_weight (v := -(N : ℤ)) W hCO hN (cf.weight _) ?_ (cf.marked _) ?_ ?_ ?_
  · rw [ToricChart.weight, map_neg, ← ToricChart.weight, W.weightMap_spec]
  · intro j hj
    show (-W.weightMap) j = 0
    rw [Pi.neg_apply, W.weightMap_finite j hj, neg_zero]
  · intro i
    have h0 := cf.order (-(N : ℤ)) i
    have h1 := hlt (-(N : ℤ)) i
    simp only [ToricChartData.coordinateExponent, cf.weight] at h0 h1
    rw [le_div_iff₀ hNq, zero_mul] at h0
    rw [div_lt_one hNq] at h1
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  · intro i
    have hz : (N : ℤ) • (-W.weightMap) - (-(N : ℤ)) • W.weightMap = 0 := by
      rw [smul_neg, neg_smul, sub_neg_eq_add, neg_add_cancel]
    rw [hz, map_zero]
    exact ⟨le_rfl, hN'⟩

end WeightIdeal
end Desingularization.WeakFactorization.ToricTowers
