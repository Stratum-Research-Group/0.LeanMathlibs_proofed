import Desingularization.WeakFactorization.ToricDomination.Radicals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private lemma monomial_add' (X : ToricChart k K) (a b : Fin X.dim → ℤ) :
    X.monomial (a + b) = X.monomial a * X.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

private lemma monomial_zero' (X : ToricChart k K) : X.monomial 0 = 1 := by
  simp only [ToricChart.monomial, ofAdd_zero, map_one, Units.val_one]

private lemma monomial_neg' (X : ToricChart k K) (a : Fin X.dim → ℤ) :
    X.monomial (-a) = (X.monomial a)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

private lemma monomial_sub' (X : ToricChart k K) (a b : Fin X.dim → ℤ) :
    X.monomial (a - b) = X.monomial a / X.monomial b := by
  rw [sub_eq_add_neg, monomial_add', monomial_neg', div_eq_mul_inv]

private lemma monomial_nsmul' (X : ToricChart k K) (n : ℕ) (a : Fin X.dim → ℤ) :
    X.monomial (n • a) = X.monomial a ^ n := by
  simp only [ToricChart.monomial, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

private lemma monomial_ne_zero' (X : ToricChart k K) (a : Fin X.dim → ℤ) : X.monomial a ≠ 0 := by
  simp only [ToricChart.monomial]
  exact Units.ne_zero _

private lemma weight_sub' (X : ToricChart k K) (a b : Fin X.dim → ℤ) :
    X.weight (a - b) = X.weight a - X.weight b := by
  simp only [ToricChart.weight, map_sub]

private lemma weight_neg' (X : ToricChart k K) (a : Fin X.dim → ℤ) : X.weight (-a) = -X.weight a := by
  simp only [ToricChart.weight, map_neg]

private lemma weight_single' (X : ToricChart k K) (j : Fin X.dim) :
    X.weight (Pi.single j 1) = X.coordWeight j := by
  simp [ToricChart.weight, ToricChart.weightHom, Pi.single_apply]

private lemma mem_exponentSet' {X : ToricChart k K} (T : ToricBasis X) (m : Fin X.dim → ℤ) :
    m ∈ T.exponentSet ↔ X.weight m = 0 ∧ (∀ i, 0 ≤ T.coordShifted i m) ∧ ∀ j, 0 ≤ T.unitShifted j m := by
  rw [ToricBasis.exponentSet, Set.mem_setOf_eq]

private lemma mem_nonUnits' (R : Subalgebra k K) (f : K) :
    f ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ f ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R f := by
  rw [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_setOf_eq]

private lemma isUnitIn_iff' (R : Subalgebra k K) (f : K) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R f ↔ f ∈ R ∧ f ≠ 0 ∧ f⁻¹ ∈ R := by
  rw [_root_.Desingularization.LogRegularModels.IsUnitIn]

private lemma mem_radical' (R : Subalgebra k K) (I : Set K) (f : K) :
    f ∈ _root_.Desingularization.LogRegularModels.radical R I ↔ f ∈ R ∧ ∃ n : ℕ, f ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R I := by
  rw [_root_.Desingularization.LogRegularModels.radical, Set.mem_setOf_eq]

private lemma mem_monomials' (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (m : K) :
    m ∈ _root_.Desingularization.LogRegularModels.monomials π R ↔ m ∈ R ∧ m ≠ 0 ∧ π R ⊆ _root_.Desingularization.LogRegularModels.radical R {m} := by
  rw [_root_.Desingularization.LogRegularModels.monomials, Set.mem_setOf_eq]

private lemma subset_spanIn' {R : Subalgebra k K} {S : Set K} {x : K} (hx : x ∈ S) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  rw [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  exact Submodule.subset_span hx

private lemma mem_spanIn_singleton' (R : Subalgebra k K) (x y : K) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ a ∈ R, x = a * y := by
  rw [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

private lemma spanIn_mul' {R : Subalgebra k K} {S : Set K} {a x : K} (ha : a ∈ R)
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    a * x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  rw [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  exact Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

private lemma spanIn_mono' {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  rw [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y z _ _ hy hz => exact add_mem hy hz
  | smul r y _ hy => exact Submodule.smul_mem _ (⟨(r : K), h r.2⟩ : R') hy

private lemma le_of_mem_spec' {A R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.spec A) : A ≤ R := by
  rw [_root_.Desingularization.LogRegularModels.spec, Set.mem_setOf_eq] at h
  obtain ⟨P, -, rfl⟩ := h
  rw [_root_.Desingularization.LogRegularModels.localizationAt]
  intro x hx
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

private lemma zero_mem_radical' (R : Subalgebra k K) (y : K) :
    (0 : K) ∈ _root_.Desingularization.LogRegularModels.radical R {y} := by
  rw [mem_radical']
  exact ⟨zero_mem _, 1, (mem_spanIn_singleton' R _ _).2 ⟨0, zero_mem _, by simp⟩⟩

private lemma radical_mul' {R : Subalgebra k K} {y a x : K} (ha : a ∈ R)
    (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R {y}) :
    a * x ∈ _root_.Desingularization.LogRegularModels.radical R {y} := by
  rw [mem_radical'] at hx ⊢
  obtain ⟨hxR, m, hm⟩ := hx
  refine ⟨mul_mem ha hxR, m, ?_⟩
  rw [mem_spanIn_singleton'] at hm ⊢
  obtain ⟨r, hr, hrm⟩ := hm
  exact ⟨a ^ m * r, mul_mem (pow_mem ha _) hr, by rw [mul_pow, hrm, mul_assoc]⟩

private lemma radical_add' {R : Subalgebra k K} {y x z : K} (hy : y ∈ R)
    (hx : x ∈ _root_.Desingularization.LogRegularModels.radical R {y})
    (hz : z ∈ _root_.Desingularization.LogRegularModels.radical R {y}) :
    x + z ∈ _root_.Desingularization.LogRegularModels.radical R {y} := by
  rw [mem_radical'] at hx hz ⊢
  obtain ⟨hxR, m, hm⟩ := hx
  obtain ⟨hzR, n, hn⟩ := hz
  refine ⟨add_mem hxR hzR, m + n - 1, ?_⟩
  have key : ∀ w : R, (w : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R {y} ↔
      w ∈ Ideal.span {(⟨y, hy⟩ : R)} := by
    intro w
    rw [mem_spanIn_singleton', Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, ha, hw⟩
      exact ⟨⟨a, ha⟩, Subtype.ext (by simp [hw])⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, by simp⟩
  have h1 : (⟨x, hxR⟩ : R) ^ m ∈ Ideal.span {(⟨y, hy⟩ : R)} := (key _).1 (by simpa using hm)
  have h2 : (⟨z, hzR⟩ : R) ^ n ∈ Ideal.span {(⟨y, hy⟩ : R)} := (key _).1 (by simpa using hn)
  have h3 := (key _).2 (Ideal.add_pow_add_pred_mem_of_pow_mem _ h1 h2)
  simpa using h3

private lemma spanIn_subset_radical' {R : Subalgebra k K} {y : K} (hy : y ∈ R) {S : Set K}
    (hS : S ⊆ _root_.Desingularization.LogRegularModels.radical R {y}) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.radical R {y} := by
  intro x hx
  rw [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem z hz => exact hS hz
  | zero => exact zero_mem_radical' R y
  | add a b _ _ ha hb => exact radical_add' hy ha hb
  | smul r z _ hz => exact radical_mul' (a := (r : K)) r.2 hz

lemma laurentMonomial_mem_span_of_mem (X : ToricChart k K) {Q : Set (Fin X.dim → ℤ)} {q : Fin X.dim → ℤ} (hq : q ∈ Q) : X.monomial q ∈ X.adjoinMonomials Q := by
  rw [ToricChart.adjoinMonomials]
  exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨q, hq, rfl⟩)

lemma radical_mono_subalgebra {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : _root_.Desingularization.LogRegularModels.radical R S ⊆ _root_.Desingularization.LogRegularModels.radical R' S := by
  intro f hf
  rw [mem_radical'] at hf ⊢
  obtain ⟨hfR, n, hn⟩ := hf
  exact ⟨h hfR, n, spanIn_mono' h hn⟩

lemma linear_eq_zero_on_closure {X : ToricChart k K} (f : (Fin X.dim → ℤ) →ₗ[ℤ] ℤ) {S : Set (Fin X.dim → ℤ)} (h : ∀ q ∈ S, f q = 0)
    {g : Fin X.dim → ℤ} (hg : g ∈ AddSubgroup.closure S) : f g = 0 := by
  have hle : AddSubgroup.closure S ≤ f.toAddMonoidHom.ker :=
    (AddSubgroup.closure_le _).2 fun q hq => by
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      exact h q hq
  have h2 := hle hg
  rw [AddMonoidHom.mem_ker] at h2
  exact h2

structure ComparisonPair (X : ToricChart k K) (N : ℕ) (sg : ℤ) (R Rt : Subalgebra k K) (D Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K) where
  toricStructure : ToricChartData X N sg R D
  toricPoint : ToricPoint X Rt Dt
  weightSection : ℤ → Fin X.dim → ℤ
  chart_condition : GoodChart X
  dominates : _root_.Desingularization.LogRegularModels.Dominates R Rt
  weightSection_spec : ∀ j, IsVariableCoordinate X j → weightSection (X.coordWeight j) ∈ X.exponentCone ∧ X.weight (weightSection (X.coordWeight j)) = X.coordWeight j ∧ toricStructure.Marked (weightSection (X.coordWeight j))
  mem_point_free_iff : ∀ j, j ∈ toricPoint.freeCoords ↔ X.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < X.numPolynomialCoords ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn Rt (X.monomial (Pi.single j 1 - weightSection (X.coordWeight j)))
  freeVector_eq : ∀ j ∈ toricPoint.freeCoords, toricPoint.freeGenerator j = Pi.single j 1 - weightSection (X.coordWeight j)
  weight_zero_mem_closure : ∀ m, X.weight m = 0 → m ∈ AddSubgroup.closure X.zeroWeightCone

def monomialRatios (Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R Rt : Subalgebra k K) : Set K :=
  {f | f ∈ R ∧ ∃ a ∈ _root_.Desingularization.LogRegularModels.monomials Dt Rt, ∃ b ∈ _root_.Desingularization.LogRegularModels.monomials Dt Rt, f = a / b}

namespace ComparisonPair
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R Rt : Subalgebra k K} {D Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
variable (p : ComparisonPair X N sg R Rt D Dt)
include p

def shiftVector (j : Fin X.dim) : Fin X.dim → ℤ := Pi.single j 1 - p.weightSection (X.coordWeight j)

private lemma rt_le_r : Rt ≤ R := by
  have h : Rt ≤ R ∧ _root_.Desingularization.LogRegularModels.nonUnits Rt ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := p.dominates
  exact h.1

lemma weight_shiftVector {j : Fin X.dim} (hj : IsVariableCoordinate X j) : X.weight (p.shiftVector j) = 0 := by
  have h1 := (p.weightSection_spec j hj).2.1
  rw [shiftVector, weight_sub', weight_single', h1, sub_self]

lemma laurentMonomial_mem_iff_of_weight_zero : ∀ m, X.weight m = 0 → (X.monomial m ∈ R ↔ m ∈ p.toricStructure.exponentSet) := by
  have hG : GoodChart X := p.chart_condition
  rw [GoodChart] at hG
  exact (hG.2.2 N sg R D p.toricStructure).2.2.2

lemma laurentMonomial_mem_of_mem_cone {q : Fin X.dim → ℤ} (hq : q ∈ p.toricStructure.exponentSet) : X.monomial q ∈ R := by
  exact (p.laurentMonomial_mem_iff_of_weight_zero q ((mem_exponentSet' _ _).1 hq).1).2 hq

lemma unitCoord_shiftVector {j : Fin X.dim} (hj : IsVariableCoordinate X j) (j' : p.toricStructure.UnitIndex) :
    p.toricStructure.unitShifted j' (p.shiftVector j) = if (j' : Fin X.dim) = j then 1 else 0 := by
  have hw := p.weight_shiftVector hj
  rw [p.toricStructure.unit_exponent j' _ hw, shiftVector, Pi.sub_apply, Pi.single_apply]
  have hm := (p.weightSection_spec j hj).2.2
  rw [ToricBasis.Marked] at hm
  rw [hm j' j'.2, sub_zero]

lemma coordExponent_neg_shiftVector_nonneg {j : Fin X.dim} (hj : IsVariableCoordinate X j) (i : Fin p.toricStructure.numCoords) : 0 ≤ p.toricStructure.coordShifted i (-p.shiftVector j) := by
  have hs := p.weightSection_spec j hj
  have h := p.toricStructure.second_condition i j hj (p.weightSection (X.coordWeight j)) hs.1
    (by rw [hs.2.1, variableExponent, weight_single'])
  rw [variableExponent] at h
  rwa [shiftVector, neg_sub]

lemma isUnit_of_isUnit_dominated {f : K} (h : _root_.Desingularization.LogRegularModels.IsUnitIn Rt f) : _root_.Desingularization.LogRegularModels.IsUnitIn R f := by
  have hd : Rt ≤ R ∧ _root_.Desingularization.LogRegularModels.nonUnits Rt ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := p.dominates
  rw [isUnitIn_iff'] at h ⊢
  exact ⟨hd.1 h.1, h.2.1, hd.1 h.2.2⟩

lemma monomialSubalgebra_le (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : X.adjoinMonomials ((p.toricPoint.faceMonoid ⊔ AddSubmonoid.closure (p.toricPoint.freeGenerator '' (p.toricPoint.freeCoords : Set (Fin X.dim))) :
    AddSubmonoid (Fin X.dim → ℤ)) : Set (Fin X.dim → ℤ)) ≤ Rt := by
  exact le_of_mem_spec' p.toricPoint.mem_spec

lemma laurentMonomial_freeVector_mem (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {j : Fin X.dim} (hj : j ∈ p.toricPoint.freeCoords) : X.monomial (p.toricPoint.freeGenerator j) ∈ Rt := by
  apply p.monomialSubalgebra_le hB
  apply laurentMonomial_mem_span_of_mem
  exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨j, hj, rfl⟩)

lemma laurentMonomial_mem_of_mem_pointCone (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {q : Fin X.dim → ℤ} (hq : q ∈ p.toricPoint.faceMonoid) : X.monomial q ∈ Rt := by
  apply p.monomialSubalgebra_le hB
  apply laurentMonomial_mem_span_of_mem
  exact AddSubmonoid.mem_sup_left hq

lemma point_free_subset_toric_free (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : p.toricPoint.freeCoords ⊆ p.toricStructure.UnitIndex := by
  intro j hj
  by_contra hjU
  have hv : IsVariableCoordinate X j := p.toricPoint.freeCoords_range j hj
  have hg : p.toricPoint.freeGenerator j = p.shiftVector j := p.freeVector_eq j hj
  have hmem := p.laurentMonomial_freeVector_mem hB hj
  have hnu := p.toricPoint.not_isUnitIn_freeGenerator j hj
  have hneg : -(p.toricPoint.freeGenerator j) ∈ p.toricStructure.exponentSet := by
    rw [mem_exponentSet', hg]
    refine ⟨by rw [weight_neg', p.weight_shiftVector hv, neg_zero],
      fun i => p.coordExponent_neg_shiftVector_nonneg hv i, fun j' => ?_⟩
    have hne : (j' : Fin X.dim) ≠ j := fun h => hjU (h ▸ j'.2)
    rw [map_neg, p.unitCoord_shiftVector hv j', if_neg hne, neg_zero]
  have hinvR := p.laurentMonomial_mem_of_mem_cone hneg
  have hd : Rt ≤ R ∧ _root_.Desingularization.LogRegularModels.nonUnits Rt ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := p.dominates
  have h1 := (mem_nonUnits' R _).1 (hd.2 ((mem_nonUnits' Rt _).2 ⟨hmem, hnu⟩))
  apply h1.2
  rw [isUnitIn_iff']
  refine ⟨h1.1, monomial_ne_zero' X _, ?_⟩
  rw [← monomial_neg']
  exact hinvR

lemma toric_free_subset_point_free : p.toricStructure.UnitIndex ⊆ p.toricPoint.freeCoords := by
  intro j hjU
  have hv : IsVariableCoordinate X j := p.toricStructure.finite_index j hjU
  have hv' : X.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < X.numPolynomialCoords := hv
  by_contra hjF
  have hU : _root_.Desingularization.LogRegularModels.IsUnitIn Rt (X.monomial (p.shiftVector j)) := by
    by_contra h
    exact hjF ((p.mem_point_free_iff j).2 ⟨hv'.1, hv'.2, h⟩)
  have hUR := (isUnitIn_iff' R _).1 (p.isUnit_of_isUnit_dominated hU)
  have hinv : X.monomial (-p.shiftVector j) ∈ R := by
    rw [monomial_neg']
    exact hUR.2.2
  have hw : X.weight (-p.shiftVector j) = 0 := by
    rw [weight_neg', p.weight_shiftVector hv, neg_zero]
  have hmem := (mem_exponentSet' _ _).1 ((p.laurentMonomial_mem_iff_of_weight_zero _ hw).1 hinv)
  have h3 := hmem.2.2 ⟨j, hjU⟩
  rw [map_neg, p.unitCoord_shiftVector hv] at h3
  simp at h3

lemma point_free_eq_toric_free (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) : p.toricPoint.freeCoords = p.toricStructure.UnitIndex := by
  exact Finset.Subset.antisymm (p.point_free_subset_toric_free hB) p.toric_free_subset_point_free

lemma unitCoord_freeVector {j : Fin X.dim} (hj : j ∈ p.toricPoint.freeCoords) (j' : p.toricStructure.UnitIndex) :
    p.toricStructure.unitShifted j' (p.toricPoint.freeGenerator j) = if (j' : Fin X.dim) = j then 1 else 0 := by
  have hv : IsVariableCoordinate X j := p.toricPoint.freeCoords_range j hj
  have hg : p.toricPoint.freeGenerator j = p.shiftVector j := p.freeVector_eq j hj
  rw [hg]
  exact p.unitCoord_shiftVector hv j'

lemma freeVector_mem_cone (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {j : Fin X.dim} (hj : j ∈ p.toricPoint.freeCoords) : p.toricPoint.freeGenerator j ∈ p.toricStructure.exponentSet := by
  have hv : IsVariableCoordinate X j := p.toricPoint.freeCoords_range j hj
  have hg : p.toricPoint.freeGenerator j = p.shiftVector j := p.freeVector_eq j hj
  have hw : X.weight (p.toricPoint.freeGenerator j) = 0 := by
    rw [hg]
    exact p.weight_shiftVector hv
  exact (p.laurentMonomial_mem_iff_of_weight_zero _ hw).1 (rt_le_r p (p.laurentMonomial_freeVector_mem hB hj))

lemma coordExponent_freeVector (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {j : Fin X.dim} (hj : j ∈ p.toricPoint.freeCoords) (i : Fin p.toricStructure.numCoords) : p.toricStructure.coordShifted i (p.toricPoint.freeGenerator j) = 0 := by
  have h1 := ((mem_exponentSet' _ _).1 (p.freeVector_mem_cone hB hj)).2.1 i
  have hv : IsVariableCoordinate X j := p.toricPoint.freeCoords_range j hj
  have hg : p.toricPoint.freeGenerator j = p.shiftVector j := p.freeVector_eq j hj
  have h2 := p.coordExponent_neg_shiftVector_nonneg hv i
  rw [map_neg, ← hg] at h2
  exact le_antisymm (by linarith) h1

lemma mem_cone_of_mem_pointCone (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {q : Fin X.dim → ℤ} (hq : q ∈ p.toricPoint.faceMonoid) : q ∈ p.toricStructure.exponentSet := by
  exact (p.laurentMonomial_mem_iff_of_weight_zero q (p.toricPoint.weight_eq_zero_of_mem q hq)).1
    (rt_le_r p (p.laurentMonomial_mem_of_mem_pointCone hB hq))

lemma unitCoord_eq_zero_of_mem_pointCone (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {q : Fin X.dim → ℤ} (hq : q ∈ p.toricPoint.faceMonoid) (j : p.toricStructure.UnitIndex) : p.toricStructure.unitShifted j q = 0 := by
  rw [p.toricStructure.unit_exponent j q (p.toricPoint.weight_eq_zero_of_mem q hq)]
  exact p.toricPoint.faceMonoid_apply_freeCoords q hq j (p.toric_free_subset_point_free j.2)

lemma exists_decomposition_of_mem_cone (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {q : Fin X.dim → ℤ} (hq : q ∈ p.toricStructure.exponentSet) : ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid,
    ∃ c : Fin X.dim → ℕ, q = (a - b) + ∑ j ∈ p.toricPoint.freeCoords, c j • p.toricPoint.freeGenerator j ∧ a - b ∈ p.toricStructure.exponentSet := by
  classical
  have hqe := (mem_exponentSet' _ _).1 hq
  let π : (Fin X.dim → ℤ) →+ (Fin X.dim → ℤ) :=
    AddMonoidHom.mk' (fun z => z - ∑ j ∈ p.toricPoint.freeCoords, z j • p.toricPoint.freeGenerator j)
      (by
        intro a b
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel)
  have hπ : ∀ z, π z = z - ∑ j ∈ p.toricPoint.freeCoords, z j • p.toricPoint.freeGenerator j :=
    fun z => rfl
  have hF : ∀ a ∈ p.toricPoint.faceMonoid, π a = a := by
    intro a ha
    rw [hπ, Finset.sum_eq_zero, sub_zero]
    intro j hj
    rw [p.toricPoint.faceMonoid_apply_freeCoords a ha j hj, zero_smul]
  have hG : ∀ j₀ ∈ p.toricPoint.freeCoords, π (p.toricPoint.freeGenerator j₀) = 0 := by
    intro j₀ hj₀
    rw [hπ, Finset.sum_eq_single j₀, (p.toricPoint.freeGenerator_spec j₀ hj₀).2.1, one_smul, sub_self]
    · intro j hj hne
      rw [(p.toricPoint.freeGenerator_spec j₀ hj₀).2.2 j hj hne, zero_smul]
    · intro h
      exact absurd hj₀ h
  have hC : ∀ z ∈ AddSubmonoid.closure (p.toricPoint.freeGenerator '' (p.toricPoint.freeCoords : Set (Fin X.dim))),
      π z = 0 := by
    intro z hz
    induction hz using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j₀, hj₀, rfl⟩ := hx
      exact hG j₀ hj₀
    | zero => exact map_zero π
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  have hS : ∀ x ∈ p.toricPoint.faceMonoid ⊔
      AddSubmonoid.closure (p.toricPoint.freeGenerator '' (p.toricPoint.freeCoords : Set (Fin X.dim))),
      π x ∈ p.toricPoint.faceMonoid := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hx
    rw [map_add, hF y hy, hC z hz, add_zero]
    exact hy
  let Gp : AddSubgroup (Fin X.dim → ℤ) :=
    { carrier := {r | ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid, π r = a - b}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by rw [map_zero, sub_zero]⟩
      add_mem' := by
        rintro r s ⟨a, ha, b, hb, hr⟩ ⟨a', ha', b', hb', hs⟩
        exact ⟨a + a', add_mem ha ha', b + b', add_mem hb hb', by rw [map_add, hr, hs]; abel⟩
      neg_mem' := by
        rintro r ⟨a, ha, b, hb, hr⟩
        exact ⟨b, hb, a, ha, by rw [map_neg, hr, neg_sub]⟩ }
  have hle : AddSubgroup.closure X.zeroWeightCone ≤ Gp := by
    rw [AddSubgroup.closure_le]
    intro m hm
    show ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid, π m = a - b
    exact ⟨π m, hS m (p.toricPoint.zeroWeightCone_subset hm), 0, zero_mem _, by rw [sub_zero]⟩
  have hqG : ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid, π q = a - b :=
    hle (p.weight_zero_mem_closure q hqe.1)
  obtain ⟨a, ha, b, hb, hab⟩ := hqG
  refine ⟨a, ha, b, hb, fun j => (q j).toNat, ?_, ?_⟩
  · have hsum : ∑ j ∈ p.toricPoint.freeCoords, (q j).toNat • p.toricPoint.freeGenerator j =
        ∑ j ∈ p.toricPoint.freeCoords, q j • p.toricPoint.freeGenerator j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjU := p.point_free_subset_toric_free hB hj
      have h0 := hqe.2.2 ⟨j, hjU⟩
      rw [p.toricStructure.unit_exponent ⟨j, hjU⟩ q hqe.1] at h0
      rw [← natCast_zsmul, Int.toNat_of_nonneg h0]
    rw [hsum, ← hab, hπ, sub_add_cancel]
  · rw [mem_exponentSet']
    refine ⟨?_, fun i => ?_, fun j => ?_⟩
    · rw [weight_sub', p.toricPoint.weight_eq_zero_of_mem a ha, p.toricPoint.weight_eq_zero_of_mem b hb,
        sub_zero]
    · rw [← hab, hπ, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
      · exact hqe.2.1 i
      · intro j hj
        rw [map_zsmul, p.coordExponent_freeVector hB hj i, smul_zero]
    · rw [map_sub, p.unitCoord_eq_zero_of_mem_pointCone hB ha, p.unitCoord_eq_zero_of_mem_pointCone hB hb,
        sub_zero]

lemma laurentMonomial_mem_monomials_of_mem_pointCone (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hDt : Dt Rt ⊆ Rt) {q : Fin X.dim → ℤ} (hq : q ∈ p.toricPoint.faceMonoid) : X.monomial q ∈ _root_.Desingularization.LogRegularModels.monomials Dt Rt := by
  have hmRt := p.laurentMonomial_mem_of_mem_pointCone hB hq
  rw [mem_monomials']
  refine ⟨hmRt, monomial_ne_zero' X q, ?_⟩
  obtain ⟨a₀, ha₀, hint, hrad⟩ := p.toricPoint.boundary_radical
  obtain ⟨Nn, hN⟩ := hint q hq
  intro f hf
  have hf' : f ∈ _root_.Desingularization.LogRegularModels.radical Rt (Dt Rt) :=
    (mem_radical' _ _ _).2 ⟨hDt hf, 1, by rw [pow_one]; exact subset_spanIn' hf⟩
  rw [hrad, mem_radical'] at hf'
  obtain ⟨hfR, n, hn⟩ := hf'
  rw [mem_radical']
  refine ⟨hfR, n * Nn, ?_⟩
  rw [mem_spanIn_singleton'] at hn ⊢
  obtain ⟨r, hr, hrn⟩ := hn
  refine ⟨r ^ Nn * X.monomial (Nn • a₀ - q),
    mul_mem (pow_mem hr _) (p.laurentMonomial_mem_of_mem_pointCone hB hN), ?_⟩
  rw [pow_mul, hrn, mul_pow, monomial_sub', monomial_nsmul', mul_assoc,
    div_mul_cancel₀ _ (monomial_ne_zero' X q)]

theorem toric_chart_over (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hDt : Dt Rt ⊆ Rt) (hxRt : X.center ≤ Rt) : Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k Dt Rt R := by
  classical
  have hRtR := rt_le_r p
  have hloc := p.toricStructure.localized
  rw [hB.spec_iff] at hloc
  rw [Desingularization.WeakFactorization.ToroidalFans.ToricChartOver]
  refine ⟨X.monomial '' {d | d ∈ p.toricStructure.exponentSet ∧
      ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid, d = a - b}, ?_, ?_, p.dominates⟩
  · rintro f ⟨d, ⟨-, a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨X.monomial a, p.laurentMonomial_mem_monomials_of_mem_pointCone hB hDt ha,
      X.monomial b, p.laurentMonomial_mem_monomials_of_mem_pointCone hB hDt hb, monomial_sub' X a b⟩
  · rw [hB.spec_iff]
    refine ⟨hloc.1, ?_⟩
    have hBR : Algebra.adjoin k ((Rt : Set K) ∪ X.monomial '' {d | d ∈ p.toricStructure.exponentSet ∧
        ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid, d = a - b}) ≤ R := by
      rw [Algebra.adjoin_le_iff]
      rintro f (hf | ⟨d, ⟨hd, -⟩, rfl⟩)
      · exact hRtR hf
      · exact p.laurentMonomial_mem_of_mem_cone hd
    have hAB : X.adjoinMonomials p.toricStructure.exponentSet ≤
        Algebra.adjoin k ((Rt : Set K) ∪ X.monomial '' {d | d ∈ p.toricStructure.exponentSet ∧
          ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid, d = a - b}) := by
      rw [ToricChart.adjoinMonomials, Algebra.adjoin_le_iff]
      rintro f (hf | ⟨q, hq, rfl⟩)
      · exact Algebra.subset_adjoin (Set.mem_union_left _ (hxRt hf))
      · obtain ⟨a, ha, b, hb, c, hqe, hab⟩ := p.exists_decomposition_of_mem_cone hB hq
        let S : AddSubmonoid (Fin X.dim → ℤ) :=
          { carrier := {v | X.monomial v ∈ Algebra.adjoin k ((Rt : Set K) ∪ X.monomial '' {d |
                d ∈ p.toricStructure.exponentSet ∧
                ∃ a ∈ p.toricPoint.faceMonoid, ∃ b ∈ p.toricPoint.faceMonoid, d = a - b})}
            zero_mem' := by
              rw [Set.mem_setOf_eq, monomial_zero']
              exact one_mem _
            add_mem' := by
              intro u v hu hv
              rw [Set.mem_setOf_eq] at hu hv ⊢
              rw [monomial_add']
              exact mul_mem hu hv }
        have h1 : a - b ∈ S :=
          Algebra.subset_adjoin (Set.mem_union_right _ ⟨a - b, ⟨hab, a, ha, b, hb, rfl⟩, rfl⟩)
        have h2 : ∀ j ∈ p.toricPoint.freeCoords, p.toricPoint.freeGenerator j ∈ S := fun j hj =>
          Algebra.subset_adjoin (Set.mem_union_left _ (p.laurentMonomial_freeVector_mem hB hj))
        have h3 : q ∈ S := by
          rw [hqe]
          exact add_mem h1 (sum_mem fun j hj => nsmul_mem (h2 j hj) _)
        exact h3
    have hx : X.adjoinMonomials p.toricStructure.exponentSet ≤ R ∧ ∀ x ∈ R,
        ∃ a ∈ X.adjoinMonomials p.toricStructure.exponentSet, ∃ b ∈ X.adjoinMonomials p.toricStructure.exponentSet,
          _root_.Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b := hloc.2
    show _ ≤ R ∧ ∀ x ∈ R, ∃ a ∈ _, ∃ b ∈ _, _root_.Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b
    refine ⟨hBR, fun x hx' => ?_⟩
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hx.2 x hx'
    exact ⟨a, hAB ha, b, hAB hb, hu, rfl⟩

lemma coordExponent_pos_of_interior (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {a₀ : Fin X.dim → ℤ} (ha₀ : a₀ ∈ p.toricPoint.faceMonoid)
    (hint : ∀ a ∈ p.toricPoint.faceMonoid, ∃ N : ℕ, N • a₀ - a ∈ p.toricPoint.faceMonoid) (i : Fin p.toricStructure.numCoords) : 0 < p.toricStructure.coordShifted i a₀ := by
  by_contra hneg
  push_neg at hneg
  have hge := ((mem_exponentSet' _ _).1 (p.mem_cone_of_mem_pointCone hB ha₀)).2.1 i
  have h0 : p.toricStructure.coordShifted i a₀ = 0 := le_antisymm hneg hge
  have hF : ∀ a ∈ p.toricPoint.faceMonoid, p.toricStructure.coordShifted i a = 0 := by
    intro a ha
    obtain ⟨n, hn⟩ := hint a ha
    have h1 := ((mem_exponentSet' _ _).1 (p.mem_cone_of_mem_pointCone hB hn)).2.1 i
    have h2 := ((mem_exponentSet' _ _).1 (p.mem_cone_of_mem_pointCone hB ha)).2.1 i
    rw [map_sub, map_nsmul, h0, smul_zero, zero_sub] at h1
    exact le_antisymm (by linarith) h2
  have hS : ∀ x ∈ p.toricPoint.faceMonoid ⊔
      AddSubmonoid.closure (p.toricPoint.freeGenerator '' (p.toricPoint.freeCoords : Set (Fin X.dim))),
      p.toricStructure.coordShifted i x = 0 := by
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hx
    clear hx
    rw [map_add, hF y hy, zero_add]
    induction hz using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact p.coordExponent_freeVector hB hj i
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  have hzw : ∀ m ∈ X.zeroWeightCone, p.toricStructure.coordShifted i m = 0 :=
    fun m hm => hS m (p.toricPoint.zeroWeightCone_subset hm)
  have he := p.toricStructure.mem_maximal (Sum.inl i)
  have hval := linear_eq_zero_on_closure (p.toricStructure.coordShifted i) hzw
    (p.weight_zero_mem_closure _ he)
  have hdual := p.toricStructure.dual (Sum.inl i) (Sum.inl i)
  rw [if_pos rfl] at hdual
  have hc : p.toricStructure.coordShifted i = p.toricStructure.coefficients (Sum.inl i) := rfl
  rw [hc, hdual] at hval
  exact one_ne_zero hval

lemma coordinate_mem (i : Fin p.toricStructure.numCoords) : p.toricStructure.coordinate i ∈ R := by
  exact ((mem_nonUnits' R _).1 (p.toricStructure.coordinate_nonunit i)).1

theorem radical_boundary_eq (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hDt : Dt Rt ⊆ Rt) :
    _root_.Desingularization.LogRegularModels.radical R {∏ i, p.toricStructure.coordinate i} = _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R (Dt Rt)) := by
  classical
  have hRtR := rt_le_r p
  obtain ⟨a₀, ha₀, hint, hrad⟩ := p.toricPoint.boundary_radical
  have hPR : (∏ i, p.toricStructure.coordinate i) ∈ R := prod_mem fun i _ => p.coordinate_mem i
  have hMRt : X.monomial a₀ ∈ Rt := p.laurentMonomial_mem_of_mem_pointCone hB ha₀
  have hw0 : X.weight a₀ = 0 := p.toricPoint.weight_eq_zero_of_mem a₀ ha₀
  have hpos : ∀ i, 0 < p.toricStructure.coordShifted i a₀ :=
    fun i => p.coordExponent_pos_of_interior hB ha₀ hint i
  have hcne : ∀ i, p.toricStructure.coordinate i ≠ 0 := fun i => monomial_ne_zero' X _
  have hG : GoodChart X := p.chart_condition
  rw [GoodChart] at hG
  have hU := (hG.2.2 N sg R D p.toricStructure).2.2.1 a₀ hw0
  have hunit0 : ∀ j, p.toricStructure.unitShifted j a₀ = 0 :=
    fun j => p.unitCoord_eq_zero_of_mem_pointCone hB ha₀ j
  simp only [hunit0, zpow_zero, Finset.prod_const_one, mul_one] at hU
  have hQ : ∏ i, p.toricStructure.coordinate i ^ p.toricStructure.coordShifted i a₀ = ∏ i, p.toricStructure.coordinate i ^ (p.toricStructure.coordShifted i a₀).toNat := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hpos i).le]
  rw [hQ] at hU
  have hQne : ∏ i, p.toricStructure.coordinate i ^ (p.toricStructure.coordShifted i a₀).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hcne i)
  obtain ⟨w, hwdef⟩ : ∃ w, w = X.monomial a₀ / ∏ i, p.toricStructure.coordinate i ^ (p.toricStructure.coordShifted i a₀).toNat := ⟨_, rfl⟩
  rw [← hwdef] at hU
  obtain ⟨hwR, hwne, hwinv⟩ := (isUnitIn_iff' R _).1 hU
  have hM : X.monomial a₀ = w * ∏ i, p.toricStructure.coordinate i ^ (p.toricStructure.coordShifted i a₀).toNat := by
    rw [hwdef, div_mul_cancel₀ _ hQne]
  have hMP : X.monomial a₀ = (w * ∏ i, p.toricStructure.coordinate i ^ ((p.toricStructure.coordShifted i a₀).toNat - 1)) * ∏ i, p.toricStructure.coordinate i := by
    rw [hM, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : 1 ≤ (p.toricStructure.coordShifted i a₀).toNat := by
      have := hpos i
      omega
    rw [← pow_succ, Nat.sub_add_cancel h1]
  have hPn : (∏ i, p.toricStructure.coordinate i) ^ (∑ i, (p.toricStructure.coordShifted i a₀).toNat) =
      (w⁻¹ * ∏ i, p.toricStructure.coordinate i ^ ((∑ i', (p.toricStructure.coordShifted i' a₀).toNat) - (p.toricStructure.coordShifted i a₀).toNat)) * X.monomial a₀ := by
    rw [hM, ← Finset.prod_pow, mul_mul_mul_comm, inv_mul_cancel₀ hwne, one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, Nat.sub_add_cancel (Finset.single_le_sum (f := fun i' => (p.toricStructure.coordShifted i' a₀).toNat)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i))]
  have hcoef1 : w * ∏ i, p.toricStructure.coordinate i ^ ((p.toricStructure.coordShifted i a₀).toNat - 1) ∈ R := mul_mem hwR (prod_mem fun i _ => pow_mem (p.coordinate_mem i) _)
  have hcoef2 : w⁻¹ * ∏ i, p.toricStructure.coordinate i ^ ((∑ i', (p.toricStructure.coordShifted i' a₀).toNat) - (p.toricStructure.coordShifted i a₀).toNat) ∈ R := mul_mem hwinv (prod_mem fun i _ => pow_mem (p.coordinate_mem i) _)
  have hMdt : ∃ kk : ℕ, X.monomial a₀ ^ kk ∈ _root_.Desingularization.LogRegularModels.spanIn Rt (Dt Rt) := by
    have h : X.monomial a₀ ∈ _root_.Desingularization.LogRegularModels.radical Rt {X.monomial a₀} :=
      (mem_radical' _ _ _).2 ⟨hMRt, 1, by rw [pow_one]; exact subset_spanIn' rfl⟩
    rw [← hrad, mem_radical'] at h
    exact h.2
  obtain ⟨kk, hkk⟩ := hMdt
  ext f
  rw [mem_radical', mem_radical']
  constructor
  · rintro ⟨hfR, m, hm⟩
    refine ⟨hfR, m * (∑ i, (p.toricStructure.coordShifted i a₀).toNat) * kk, ?_⟩
    rw [mem_spanIn_singleton'] at hm
    obtain ⟨r, hr, hrm⟩ := hm
    rw [pow_mul, pow_mul, hrm, mul_pow, hPn, ← mul_assoc, mul_pow]
    exact spanIn_mul' (pow_mem (mul_mem (pow_mem hr _) hcoef2) _)
      (subset_spanIn' (spanIn_mono' hRtR hkk))
  · rintro ⟨hfR, m, hm⟩
    have hsub : _root_.Desingularization.LogRegularModels.spanIn R
        (_root_.Desingularization.LogRegularModels.spanIn R (Dt Rt)) ⊆
        _root_.Desingularization.LogRegularModels.radical R {∏ i, p.toricStructure.coordinate i} := by
      apply spanIn_subset_radical' hPR
      apply spanIn_subset_radical' hPR
      intro g hg
      have hg' : g ∈ _root_.Desingularization.LogRegularModels.radical Rt (Dt Rt) :=
        (mem_radical' _ _ _).2 ⟨hDt hg, 1, by rw [pow_one]; exact subset_spanIn' hg⟩
      rw [hrad, mem_radical'] at hg'
      obtain ⟨hgRt, n, hn⟩ := hg'
      rw [mem_spanIn_singleton'] at hn
      obtain ⟨r, hr, hrn⟩ := hn
      rw [mem_radical']
      refine ⟨hRtR hgRt, n, ?_⟩
      rw [mem_spanIn_singleton']
      refine ⟨r * (w * ∏ i, p.toricStructure.coordinate i ^ ((p.toricStructure.coordShifted i a₀).toNat - 1)), mul_mem (hRtR hr) hcoef1, ?_⟩
      rw [hrn, hMP]
      ring
    have h := hsub hm
    rw [mem_radical'] at h
    obtain ⟨-, n, hn⟩ := h
    exact ⟨hfR, m * n, by rw [pow_mul]; exact hn⟩

end ComparisonPair

end Desingularization.WeakFactorization.ToricDomination
