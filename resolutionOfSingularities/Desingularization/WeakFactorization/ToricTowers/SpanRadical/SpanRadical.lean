import Desingularization.WeakFactorization.ToricTowers.TowerHypotheses
import Desingularization.WeakFactorization.TorusChart.CenterTransversality.Generators
import Desingularization.WeakFactorization.ToricTowers.Persistence.Persistence
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

namespace SpanRadical
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma span_span (R : Subalgebra k K) (S : Set K) : _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R S := by
  apply Set.Subset.antisymm
  · intro x hx
    simpa [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_eq] using hx
  · exact fun x hx => Submodule.subset_span hx

lemma span_mono (R : Subalgebra k K) {S S' : Set K} (h : S ⊆ S') : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S' := by
  intro x hx
  exact Submodule.span_mono h hx

lemma subset_span (R : Subalgebra k K) (S : Set K) : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
  intro x hx
  exact Submodule.subset_span hx

lemma mem_radical_iff {R : Subalgebra k K} {m : K} (hm : m ∈ R) {x : K} (hx : x ∈ R) :
    x ∈ _root_.Desingularization.LogRegularModels.radical R {m} ↔ (⟨x, hx⟩ : R) ∈ (Ideal.span {(⟨m, hm⟩ : R)}).radical := by
  simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn,
    Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨-, n, a, ha⟩
    refine ⟨n, Ideal.mem_span_singleton'.mpr ⟨a, Subtype.ext ?_⟩⟩
    simpa [Subalgebra.smul_def] using ha
  · rintro ⟨n, hn⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hn
    refine ⟨hx, n, a, ?_⟩
    have := congrArg Subtype.val ha
    simpa [Subalgebra.smul_def] using this

lemma span_subset_radical {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ _root_.Desingularization.LogRegularModels.radical R {m}) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.radical R {m} := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx' => exact hS hx'
  | zero =>
    refine ⟨R.zero_mem, 1, ?_⟩
    simp [_root_.Desingularization.LogRegularModels.spanIn]
  | add x z _ _ ihx ihz =>
    have hxR : x ∈ R := ihx.1
    have hzR : z ∈ R := ihz.1
    have h1 := (mem_radical_iff hm hxR).mp ihx
    have h2 := (mem_radical_iff hm hzR).mp ihz
    have h3 := (mem_radical_iff hm (R.add_mem hxR hzR)).mpr
    exact h3 (by simpa using Ideal.add_mem _ h1 h2)
  | smul a x _ ihx =>
    have hxR : x ∈ R := ihx.1
    have h1 := (mem_radical_iff hm hxR).mp ihx
    have hax : a • x ∈ R := by
      rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hxR
    refine (mem_radical_iff hm hax).mpr ?_
    have := Ideal.mul_mem_left _ a h1
    convert this using 1

lemma radical_mono {R R' : Subalgebra k K} (h : R ≤ R') {m : K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R {m}) : x ∈ _root_.Desingularization.LogRegularModels.radical R' {m} := by
  obtain ⟨hxR, n, hn⟩ := hx
  refine ⟨h hxR, n, ?_⟩
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton] at hn ⊢
  obtain ⟨a, ha⟩ := hn
  exact ⟨⟨a, h a.2⟩, by simpa [Subalgebra.smul_def] using ha⟩

lemma mem_radical_of_pow_mem {R : Subalgebra k K} {m : K} (hm : m ∈ R) {x : K} (hx : x ∈ R) (n : ℕ)
    (h : x ^ n ∈ _root_.Desingularization.LogRegularModels.radical R {m}) : x ∈ _root_.Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨-, j, hj⟩ := h
  exact ⟨hx, n * j, by rwa [pow_mul]⟩

end SpanRadical

open SpanRadical

private lemma spanIn_subset_of_le {k K : Type u} [Field k] [Field K] [Algebra k K] {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have e : a • y = (⟨a, h a.2⟩ : R') • y := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hy

private lemma spanIn_singleton_mul_unit {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {a u : K}
    (hu : u ∈ R) (hu' : u⁻¹ ∈ R) (hu0 : u ≠ 0) :
    _root_.Desingularization.LogRegularModels.spanIn R {a * u} = _root_.Desingularization.LogRegularModels.spanIn R {a} := by
  have hunit : IsUnit (⟨u, hu⟩ : R) :=
    isUnit_iff_exists_inv.mpr ⟨⟨u⁻¹, hu'⟩, Subtype.ext (by simp [hu0])⟩
  have e : a * u = (⟨u, hu⟩ : R) • a := by simp [Subalgebra.smul_def, mul_comm]
  simp only [_root_.Desingularization.LogRegularModels.spanIn, e, Submodule.span_singleton_smul_eq hunit]

theorem kappa_lifts (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.KappaLifts k := by
  intro K _ _ X N sg R R' D D' T T' hC hdom hU
  have hw0 : X.weight (T.weightMap - T'.weightMap) = 0 := by
    rw [Persistence.weight_sub, T.weightMap_spec, T'.weightMap_spec, sub_self]
  have hcoord : ∀ i, T'.coordShifted i (T.weightMap - T'.weightMap) = 0 :=
    fun i => Persistence.coordinate_kappa_sub_eq_zero T T' hC hdom.1 i
  have hunit : ∀ j : ↥T'.UnitIndex, T'.unitShifted j (T.weightMap - T'.weightMap) = 0 := by
    intro j
    rw [T'.unit_exponent j _ hw0, Pi.sub_apply, T.weightMap_finite j (hU j.2), T'.weightMap_finite j j.2, sub_self]
  have hwm : X.weight (sg • (T.weightMap - T'.weightMap)) = 0 := by
    rw [Persistence.weight_zsmul, hw0, mul_zero]
  have hu := (hC.2.2 N sg R' D' T').2.2.1 _ hwm
  have hden : (∏ i, T'.coordinate i ^ (T'.coordShifted i) (sg • (T.weightMap - T'.weightMap))) *
      ∏ j, T'.unit j ^ (T'.unitShifted j) (sg • (T.weightMap - T'.weightMap)) = 1 := by
    have h1 : ∀ i, T'.coordShifted i (sg • (T.weightMap - T'.weightMap)) = 0 := fun i => by
      rw [map_zsmul, hcoord, smul_zero]
    have h2 : ∀ j, T'.unitShifted j (sg • (T.weightMap - T'.weightMap)) = 0 := fun j => by
      rw [map_zsmul, hunit, smul_zero]
    simp only [h1, h2, zpow_zero, Finset.prod_const_one, mul_one]
  rw [hden, div_one] at hu
  obtain ⟨huR, hu0, huinv⟩ := hu
  have hmono : X.monomial (sg • T.weightMap) =
      X.monomial (sg • T'.weightMap) * X.monomial (sg • (T.weightMap - T'.weightMap)) := by
    rw [← Persistence.monomial_add, smul_sub, add_sub_cancel]
  have key : ∀ (f : (Fin X.dim → ℤ) →ₗ[ℤ] ℤ), f (T.weightMap - T'.weightMap) = 0 → ∀ e : Fin X.dim → ℤ,
      f ((N : ℤ) • e - X.weight e • T.weightMap) = f ((N : ℤ) • e - X.weight e • T'.weightMap) := by
    intro f hf e
    have he : (N : ℤ) • e - X.weight e • T.weightMap =
        ((N : ℤ) • e - X.weight e • T'.weightMap) - X.weight e • (T.weightMap - T'.weightMap) := by
      rw [smul_sub]; abel
    rw [he, map_sub, map_zsmul, hf, smul_zero, sub_zero]
  refine ⟨{ T' with
      weightMap := T.weightMap
      weightMap_spec := T.weightMap_spec
      weightMap_finite := fun j hj => T.weightMap_finite j (hU hj)
      unit_eq := by
        rw [hmono, spanIn_singleton_mul_unit huR huinv hu0]
        exact T'.unit_eq
      third_condition := fun e he => by
        obtain ⟨h1, h2⟩ := T'.third_condition e he
        exact ⟨fun i => by rw [key _ (hcoord i)]; exact h1 i, fun j => by rw [key _ (hunit j)]; exact h2 j⟩
      third_condition_strong := by
        obtain ⟨e, he, hpos, h1, h2⟩ := T'.third_condition_strong
        exact ⟨e, he, hpos, fun i => by rw [key _ (hcoord i)]; exact h1 i,
          fun j => by rw [key _ (hunit j)]; exact h2 j⟩ }, rfl, rfl⟩

theorem principal_monomial_lifts (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.PrincipalMonomialLifts k := by
  intro K _ _ J D D' R R' _ hdom hJ hD' hprin hmono
  have hle : R ≤ R' := hdom.1
  have hJsub : J R ⊆ J R' := by rw [hJ]; exact SpanRadical.subset_span R' _
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg⟩ := hprin
    refine ⟨g, ?_⟩
    rw [hJ, hg]
    apply Set.Subset.antisymm
    · calc _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R {g})
          ⊆ _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R' {g}) :=
            SpanRadical.span_mono R' (spanIn_subset_of_le hle {g})
        _ = _ := SpanRadical.span_span R' {g}
    · exact SpanRadical.span_mono R' (SpanRadical.subset_span R {g})
  · have hmon : J R ∩ _root_.Desingularization.LogRegularModels.monomials D R ⊆
        J R' ∩ _root_.Desingularization.LogRegularModels.monomials D' R' := by
      rintro m ⟨hmJ, hmR, hm0, hDm⟩
      refine ⟨hJsub hmJ, hle hmR, hm0, ?_⟩
      intro f hf
      obtain ⟨hfR, n, hn⟩ := hD' f hf
      have hsub : _root_.Desingularization.LogRegularModels.spanIn R' (D R) ⊆
          _root_.Desingularization.LogRegularModels.radical R' {m} :=
        SpanRadical.span_subset_radical (hle hmR) (fun y hy => SpanRadical.radical_mono hle (hDm hy))
      rw [SpanRadical.span_span] at hn
      exact SpanRadical.mem_radical_of_pow_mem (hle hmR) hfR n (hsub hn)
    apply Set.Subset.antisymm
    · calc J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R) := hJ
        _ = _root_.Desingularization.LogRegularModels.spanIn R'
              (_root_.Desingularization.LogRegularModels.spanIn R (J R ∩ _root_.Desingularization.LogRegularModels.monomials D R)) := by
            rw [← hmono]
        _ ⊆ _root_.Desingularization.LogRegularModels.spanIn R'
              (_root_.Desingularization.LogRegularModels.spanIn R' (J R ∩ _root_.Desingularization.LogRegularModels.monomials D R)) :=
            SpanRadical.span_mono R' (spanIn_subset_of_le hle _)
        _ = _root_.Desingularization.LogRegularModels.spanIn R' (J R ∩ _root_.Desingularization.LogRegularModels.monomials D R) :=
            SpanRadical.span_span R' _
        _ ⊆ _ := SpanRadical.span_mono R' hmon
    · calc _ ⊆ _root_.Desingularization.LogRegularModels.spanIn R' (J R') := SpanRadical.span_mono R' Set.inter_subset_left
        _ = J R' := by rw [hJ, SpanRadical.span_span]

end Desingularization.WeakFactorization.ToricTowers
