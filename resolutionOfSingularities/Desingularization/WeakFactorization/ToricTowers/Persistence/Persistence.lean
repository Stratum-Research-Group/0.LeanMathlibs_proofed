import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

namespace Persistence
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma monomial_add (X : ToricChart k K) (a b : Fin X.dim → ℤ) : X.monomial (a + b) = X.monomial a * X.monomial b := by
  rw [ToricChart.monomial, ToricChart.monomial, ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

lemma monomial_ne_zero (X : ToricChart k K) (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  rw [ToricChart.monomial]
  exact Units.ne_zero _

lemma monomial_sub (X : ToricChart k K) (a b : Fin X.dim → ℤ) : X.monomial (a - b) = X.monomial a / X.monomial b := by
  rw [ToricChart.monomial, ToricChart.monomial, ToricChart.monomial, ofAdd_sub, map_div, Units.val_div_eq_div_val]

lemma weight_sub (X : ToricChart k K) (a b : Fin X.dim → ℤ) : X.weight (a - b) = X.weight a - X.weight b := by
  rw [ToricChart.weight, ToricChart.weight, ToricChart.weight, map_sub]

lemma weight_zsmul (X : ToricChart k K) (c : ℤ) (a : Fin X.dim → ℤ) : X.weight (c • a) = c * X.weight a := by
  rw [ToricChart.weight, ToricChart.weight, map_zsmul, smul_eq_mul]

lemma span_mono_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul a y _ hy =>
    have ha : ((a : K) ∈ R') := h a.2
    have he : (a • y : K) = (⟨(a : K), ha⟩ : R') • y := rfl
    rw [he]
    exact Submodule.smul_mem _ _ hy

lemma span_eq_singleton_of_le {R R' : Subalgebra k K} (h : R ≤ R') (A : Set K) (b : K)
    (hR : _root_.Desingularization.LogRegularModels.spanIn R A = _root_.Desingularization.LogRegularModels.spanIn R {b}) : _root_.Desingularization.LogRegularModels.spanIn R' A = _root_.Desingularization.LogRegularModels.spanIn R' {b} := by
  have h1 : A ⊆ _root_.Desingularization.LogRegularModels.spanIn R' {b} := by
    intro a ha
    have ha' : a ∈ _root_.Desingularization.LogRegularModels.spanIn R A := Submodule.subset_span ha
    rw [hR] at ha'
    exact span_mono_of_le h {b} ha'
  have h2 : b ∈ _root_.Desingularization.LogRegularModels.spanIn R' A := by
    have hb : b ∈ _root_.Desingularization.LogRegularModels.spanIn R {b} := Submodule.subset_span rfl
    rw [← hR] at hb
    exact span_mono_of_le h A hb
  change ((Submodule.span R' A : Submodule R' K) : Set K) = ((Submodule.span R' {b} : Submodule R' K) : Set K)
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.2 h1
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h2)

lemma div_mem_of_mem_span_singleton {R : Subalgebra k K} {x y : K} (hy : y ≠ 0) (h : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {y}) :
    x / y ∈ R := by
  change x ∈ Submodule.span R {y} at h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  have he : (a • y : K) = (a : K) * y := rfl
  rw [he, mul_div_assoc, div_self hy, mul_one]
  exact a.2

lemma coordinate_kappa_sub_eq_zero {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R R' : Subalgebra k K} {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : ToricChartData X N sg R D) (T' : ToricChartData X N sg R' D') (hC : GoodChart X) (hRR : R ≤ R') (i : Fin T'.numCoords) :
    T'.coordShifted i (T.weightMap - T'.weightMap) = 0 := by
  have hsg : sg ≠ 0 := by
    obtain ⟨e, -, he, -⟩ := T.third_condition_strong
    rintro rfl
    simp at he
  have hA := T.unit_eq
  have hA' := T'.unit_eq
  rw [chartWeightIdeal] at hA hA'
  have hB := span_eq_singleton_of_le hRR _ _ hA
  rw [hB] at hA'
  have hu : X.monomial (sg • T.weightMap) ∈ _root_.Desingularization.LogRegularModels.spanIn R' {X.monomial (sg • T'.weightMap)} := by
    rw [← hA']
    exact Submodule.subset_span rfl
  have hv : X.monomial (sg • T'.weightMap) ∈ _root_.Desingularization.LogRegularModels.spanIn R' {X.monomial (sg • T.weightMap)} := by
    rw [hA']
    exact Submodule.subset_span rfl
  have h1 := div_mem_of_mem_span_singleton (monomial_ne_zero X _) hu
  have h2 := div_mem_of_mem_span_singleton (monomial_ne_zero X _) hv
  rw [← monomial_sub] at h1 h2
  have hw1 : X.weight (sg • T.weightMap - sg • T'.weightMap) = 0 := by
    rw [weight_sub, weight_zsmul, weight_zsmul, T.weightMap_spec, T'.weightMap_spec, sub_self]
  have hw2 : X.weight (sg • T'.weightMap - sg • T.weightMap) = 0 := by
    rw [weight_sub, weight_zsmul, weight_zsmul, T.weightMap_spec, T'.weightMap_spec, sub_self]
  unfold GoodChart at hC
  have hG := hC.2.2 N sg R' D' T'
  have hS1 := (hG.2.2.2 _ hw1).1 h1
  have hS2 := (hG.2.2.2 _ hw2).1 h2
  rw [ToricBasis.exponentSet, Set.mem_ofPred_eq] at hS1 hS2
  have a1 := hS1.2.1 i
  have a2 := hS2.2.1 i
  rw [← smul_sub, map_zsmul, smul_eq_mul] at a1 a2
  have a3 : (T'.coordShifted i) (T'.weightMap - T.weightMap) = - (T'.coordShifted i) (T.weightMap - T'.weightMap) := by
    rw [← map_neg, neg_sub]
  rw [a3] at a2
  have hz : sg * (T'.coordShifted i) (T.weightMap - T'.weightMap) = 0 := by
    nlinarith
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h hsg
  · exact h

end Persistence

open Persistence in
theorem hypotheses_persist (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.LevelPersists k := by
  intro K _ _ X N sg R R' D D' T T' Λ r hC hDom hU hL S hS hcard
  obtain ⟨g, hg, hgM, hgS, hmin⟩ := hL S hS hcard
  refine ⟨g, hg, ?_, hgS, ?_⟩
  · rw [ToricBasis.Marked] at hgM ⊢
    intro j hj
    exact hgM j (hU hj)
  · intro m hm hmS i
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simp [ToricChartData.coordinateExponent]
    have hk := coordinate_kappa_sub_eq_zero T T' hC hDom.1 i
    have hshift : ∀ x : Fin X.dim → ℤ, (T'.coordShifted i) ((N : ℤ) • x - X.weight x • T'.weightMap) =
        (T'.coordShifted i) ((N : ℤ) • x - X.weight x • T.weightMap) := by
      intro x
      have he : (N : ℤ) • x - X.weight x • T'.weightMap =
          ((N : ℤ) • x - X.weight x • T.weightMap) + X.weight x • (T.weightMap - T'.weightMap) := by
        rw [smul_sub]
        abel
      rw [he, map_add, map_zsmul, hk, smul_zero, add_zero]
    have hw0 : ∀ x : Fin X.dim → ℤ, X.weight ((N : ℤ) • x - X.weight x • T.weightMap) = 0 := by
      intro x
      rw [weight_sub, weight_zsmul, weight_zsmul, T.weightMap_spec]
      ring
    set d := ((N : ℤ) • m - X.weight m • T.weightMap) - ((N : ℤ) • g - X.weight g • T.weightMap) with hd
    have hdw : X.weight d = 0 := by
      rw [hd, weight_sub, hw0, hw0, sub_zero]
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    have hdT : d ∈ T.exponentSet := by
      rw [ToricBasis.exponentSet, Set.mem_ofPred_eq]
      refine ⟨hdw, ?_, ?_⟩
      · intro i'
        have h := hmin m hm hmS i'
        rw [ToricChartData.coordinateExponent, ToricChartData.coordinateExponent,
          div_le_div_iff_of_pos_right hNq, Int.cast_le] at h
        rw [hd, map_sub]
        linarith
      · intro j
        have h3 := ((T.third_condition m hm).2 j)
        have hg0 : (T.unitShifted j) ((N : ℤ) • g - X.weight g • T.weightMap) = 0 := by
          rw [T.unit_exponent j _ (hw0 g)]
          simp [hgM j j.2, T.weightMap_finite j j.2]
        rw [hd, map_sub, hg0, sub_zero]
        exact h3
    unfold GoodChart at hC
    have hR : X.monomial d ∈ R := ((hC.2.2 N sg R D T).2.2.2 d hdw).2 hdT
    have hR' : X.monomial d ∈ R' := hDom.1 hR
    have hdT' := ((hC.2.2 N sg R' D' T').2.2.2 d hdw).1 hR'
    rw [ToricBasis.exponentSet, Set.mem_ofPred_eq] at hdT'
    have hi := hdT'.2.1 i
    rw [hd, map_sub] at hi
    rw [ToricChartData.coordinateExponent, ToricChartData.coordinateExponent, hshift, hshift,
      div_le_div_iff_of_pos_right hNq, Int.cast_le]
    linarith

end Desingularization.WeakFactorization.ToricTowers
