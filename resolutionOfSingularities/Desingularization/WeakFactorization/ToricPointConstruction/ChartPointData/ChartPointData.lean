import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.WeakFactorization.ToricPointConstruction.WeightZeroMonoid
import Desingularization.WeakFactorization.FreeFactorSplitting.MonomialArithmetic
import Desingularization.CommutativeAlgebra.Saturation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

structure ChartPointData (k K : Type u) [Field k] [Field K] [Algebra k K] where
  chart : ToricChart k K
  invertedIndices : Finset (Fin chart.dim)
  levels : Finset ℤ
  generator : ℤ → (Fin chart.dim → ℤ)
  shift : Fin chart.dim → (Fin chart.dim → ℤ)
  level : Fin chart.dim → ℤ
  point : Subalgebra k K

namespace ChartPointData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (D : ChartPointData k K)

def weightSlice (l : ℤ) : Set (Fin D.chart.dim → ℤ) := {m | m ∈ D.chart.invertedCone D.invertedIndices ∧ D.chart.weight m = l}

def generatorSet : Set (Fin D.chart.dim → ℤ) := D.weightSlice 0 ∪ {x | ∃ l ∈ D.levels, ∃ m ∈ D.weightSlice l, x = m - D.generator l}

def generatedMonoid : AddSubmonoid (Fin D.chart.dim → ℤ) := _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (AddSubmonoid.closure D.generatorSet)

def unitVector (j : Fin D.chart.dim) : Fin D.chart.dim → ℤ := Pi.single j 1 - D.shift j - D.generator (D.level j)

def IsVariableIndex (j : Fin D.chart.dim) : Prop := D.chart.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < D.chart.numPolynomialCoords

noncomputable def freeIndices : Finset (Fin D.chart.dim) := by
  classical exact Finset.univ.filter fun j => D.IsVariableIndex j ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial (D.unitVector j))

theorem mem_freeIndices {j : Fin D.chart.dim} : j ∈ D.freeIndices ↔ D.IsVariableIndex j ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial (D.unitVector j)) := by
  unfold freeIndices
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

structure Hypotheses : Prop where
  inv : ∀ j ∈ D.invertedIndices, (j : ℕ) < D.chart.numPolynomialCoords
  generator_mem : ∀ l ∈ D.levels, D.generator l ∈ D.weightSlice l
  monomial_sub_generator_mem : ∀ l ∈ D.levels, ∀ m ∈ D.weightSlice l, D.chart.monomial (m - D.generator l) ∈ D.point
  shift_spec : ∀ j, D.IsVariableIndex j → D.level j ∈ D.levels ∧ D.shift j ∈ D.chart.invertedCone D.invertedIndices ∧ -D.shift j ∈ D.chart.invertedCone D.invertedIndices ∧
    D.chart.coordWeight j = D.level j + D.chart.weight (D.shift j)
  weightSlice_zero_mem : ∀ m ∈ D.weightSlice 0, D.chart.monomial m ∈ D.point
  saturated : ∀ x : Fin D.chart.dim → ℤ, ∀ n : ℕ, 0 < n → D.chart.monomial x ^ n ∈ D.point → D.chart.monomial x ∈ D.point

variable {D}

private theorem mem_invertedCone_iff' {C : ToricChart k K} {Inv : Finset (Fin C.dim)} {m : Fin C.dim → ℤ} :
    m ∈ C.invertedCone Inv ↔ ∀ j : Fin C.dim, (j : ℕ) < C.numPolynomialCoords → j ∉ Inv → 0 ≤ m j := Iff.rfl

private theorem mem_weightSlice_iff' {l : ℤ} {m : Fin D.chart.dim → ℤ} :
    m ∈ D.weightSlice l ↔ m ∈ D.chart.invertedCone D.invertedIndices ∧ D.chart.weight m = l := Iff.rfl

private theorem weight_add' (C : ToricChart k K) (a b : Fin C.dim → ℤ) : C.weight (a + b) = C.weight a + C.weight b :=
  map_add C.weightHom a b

private theorem weight_sub' (C : ToricChart k K) (a b : Fin C.dim → ℤ) : C.weight (a - b) = C.weight a - C.weight b :=
  map_sub C.weightHom a b

private theorem weight_neg' (C : ToricChart k K) (a : Fin C.dim → ℤ) : C.weight (-a) = -C.weight a :=
  map_neg C.weightHom a

private theorem monomial_add' (C : ToricChart k K) (a b : Fin C.dim → ℤ) : C.monomial (a + b) = C.monomial a * C.monomial b := by
  unfold ToricChart.monomial
  rw [ofAdd_add, map_mul, Units.val_mul]

private theorem monomial_zero' (C : ToricChart k K) : C.monomial 0 = 1 := by
  unfold ToricChart.monomial
  rw [ofAdd_zero, map_one, Units.val_one]

private theorem monomial_nsmul' (C : ToricChart k K) (n : ℕ) (a : Fin C.dim → ℤ) : C.monomial (n • a) = C.monomial a ^ n := by
  unfold ToricChart.monomial
  rw [ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

private theorem monomial_ne_zero' (C : ToricChart k K) (a : Fin C.dim → ℤ) : C.monomial a ≠ 0 := by
  unfold ToricChart.monomial
  exact Units.ne_zero _

private theorem monomial_inv' (C : ToricChart k K) (a : Fin C.dim → ℤ) : (C.monomial a)⁻¹ = C.monomial (-a) := by
  have h : C.monomial (-a) * C.monomial a = 1 := by
    rw [← monomial_add', neg_add_cancel, monomial_zero']
  exact (eq_inv_of_mul_eq_one_left h).symm

theorem add_mem_invertedCone {x y : Fin D.chart.dim → ℤ} (hx : x ∈ D.chart.invertedCone D.invertedIndices) (hy : y ∈ D.chart.invertedCone D.invertedIndices) :
    x + y ∈ D.chart.invertedCone D.invertedIndices := by
  rw [mem_invertedCone_iff'] at hx hy ⊢
  intro j hj hjn
  have h1 := hx j hj hjn
  have h2 := hy j hj hjn
  simp only [Pi.add_apply]
  omega

theorem single_mem_invertedCone (j : Fin D.chart.dim) : (Pi.single j 1 : Fin D.chart.dim → ℤ) ∈ D.chart.invertedCone D.invertedIndices := by
  rw [mem_invertedCone_iff']
  intro i _ _
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

theorem zero_mem_invertedCone : (0 : Fin D.chart.dim → ℤ) ∈ D.chart.invertedCone D.invertedIndices := by
  rw [mem_invertedCone_iff']
  intro i _ _
  simp

theorem unit_coord_eq_zero {κ : Fin D.chart.dim → ℤ} (h1 : κ ∈ D.chart.invertedCone D.invertedIndices) (h2 : -κ ∈ D.chart.invertedCone D.invertedIndices) {i : Fin D.chart.dim}
    (hi : (i : ℕ) < D.chart.numPolynomialCoords) (hi' : i ∉ D.invertedIndices) : κ i = 0 := by
  rw [mem_invertedCone_iff'] at h1 h2
  have a := h1 i hi hi'
  have b := h2 i hi hi'
  simp only [Pi.neg_apply] at b
  omega

theorem weight_single (j : Fin D.chart.dim) : D.chart.weight (Pi.single j 1) = D.chart.coordWeight j := by
  show ∑ i, D.chart.coordWeight i * (Pi.single j 1 : Fin D.chart.dim → ℤ) i = D.chart.coordWeight j
  simp [Pi.single_apply]

theorem weight_unitVector (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) : D.chart.weight (D.unitVector j) = 0 := by
  obtain ⟨hl, -, -, hw⟩ := H.shift_spec j hj
  have hg : D.chart.weight (D.generator (D.level j)) = D.level j := ((mem_weightSlice_iff').1 (H.generator_mem _ hl)).2
  have e : D.chart.weight (D.unitVector j) = D.chart.weight (Pi.single j 1) - D.chart.weight (D.shift j) - D.chart.weight (D.generator (D.level j)) := by
    unfold unitVector
    rw [weight_sub', weight_sub']
  rw [e, weight_single, hg, hw]
  ring

theorem add_mem_weightSlice {x y : Fin D.chart.dim → ℤ} {l l' : ℤ} (hx : x ∈ D.weightSlice l) (hy : y ∈ D.weightSlice l') : x + y ∈ D.weightSlice (l + l') := by
  rw [mem_weightSlice_iff'] at hx hy ⊢
  refine ⟨add_mem_invertedCone hx.1 hy.1, ?_⟩
  rw [weight_add', hx.2, hy.2]

theorem sub_generator_mem_generatorSet {l : ℤ} (hl : l ∈ D.levels) {m : Fin D.chart.dim → ℤ} (hm : m ∈ D.weightSlice l) : m - D.generator l ∈ D.generatorSet := by
  unfold generatorSet
  exact Set.mem_union_right _ ⟨l, hl, m, hm, rfl⟩

theorem mem_generatorSet_of_mem_weightSlice_zero {m : Fin D.chart.dim → ℤ} (hm : m ∈ D.weightSlice 0) : m ∈ D.generatorSet := by
  unfold generatorSet
  exact Set.mem_union_left _ hm

theorem generatorSet_subset_generatedMonoid : D.generatorSet ⊆ D.generatedMonoid := by
  intro x hx
  unfold generatedMonoid
  exact _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (AddSubmonoid.subset_closure hx)

theorem single_sub_shift_mem_weightSlice (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) : Pi.single j 1 - D.shift j ∈ D.weightSlice (D.level j) := by
  obtain ⟨-, -, hneg, hw⟩ := H.shift_spec j hj
  rw [mem_weightSlice_iff']
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact add_mem_invertedCone (single_mem_invertedCone j) hneg
  · rw [weight_sub', weight_single, hw]
    ring

theorem unitVector_mem_generatorSet (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) : D.unitVector j ∈ D.generatorSet := by
  obtain ⟨hl, -, -, -⟩ := H.shift_spec j hj
  exact sub_generator_mem_generatorSet hl (single_sub_shift_mem_weightSlice H hj)

theorem monomial_mem_of_mem_generatorSet (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.generatorSet) : D.chart.monomial x ∈ D.point := by
  unfold generatorSet at hx
  rcases hx with hx | ⟨l, hl, m, hm, rfl⟩
  · exact H.weightSlice_zero_mem x hx
  · exact H.monomial_sub_generator_mem l hl m hm

theorem monomial_mem_of_mem_generatedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.generatedMonoid) : D.chart.monomial x ∈ D.point := by
  have key : ∀ y ∈ AddSubmonoid.closure D.generatorSet, D.chart.monomial y ∈ D.point := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy => exact monomial_mem_of_mem_generatorSet H hy
    | zero => rw [monomial_zero']; exact one_mem _
    | add a b _ _ ha hb => rw [monomial_add']; exact mul_mem ha hb
  obtain ⟨n, hn, hnx⟩ := (_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation).1 hx
  apply H.saturated x n hn
  rw [← monomial_nsmul']
  exact key _ hnx

theorem isUnitIn_of_mul {a b : K} (ha : a ∈ D.point) (hb : b ∈ D.point) (h : _root_.Desingularization.LogRegularModels.IsUnitIn D.point (a * b)) : _root_.Desingularization.LogRegularModels.IsUnitIn D.point a := by
  obtain ⟨-, hab, hinv⟩ := h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
  refine ⟨ha, ha0, ?_⟩
  have e : a⁻¹ = b * (a * b)⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hb0, mul_one]
  rw [e]
  exact mul_mem hb hinv

theorem isUnitIn_monomial_unitVector (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) (h : -D.unitVector j ∈ D.generatorSet) : _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial (D.unitVector j)) := by
  have h1 := monomial_mem_of_mem_generatorSet H (unitVector_mem_generatorSet H hj)
  have h2 := monomial_mem_of_mem_generatorSet H h
  refine ⟨h1, monomial_ne_zero' _ _, ?_⟩
  rw [monomial_inv']
  exact h2

theorem not_mem_invertedIndices_of_mem_freeIndices (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices) : j ∉ D.invertedIndices := by
  rw [mem_freeIndices] at hj
  obtain ⟨hv, hnu⟩ := hj
  intro hinv
  apply hnu
  apply isUnitIn_monomial_unitVector H hv
  apply mem_generatorSet_of_mem_weightSlice_zero
  obtain ⟨hl, hs, hns, -⟩ := H.shift_spec j hv
  have hg := (mem_weightSlice_iff'.1 (H.generator_mem _ hl)).1
  rw [mem_invertedCone_iff'] at hg
  rw [mem_weightSlice_iff']
  refine ⟨?_, ?_⟩
  · rw [mem_invertedCone_iff']
    intro i hi hi'
    have hij : i ≠ j := fun e => hi' (e ▸ hinv)
    have h0 := unit_coord_eq_zero hs hns hi hi'
    have h3 := hg i hi hi'
    simp only [unitVector, Pi.neg_apply, Pi.sub_apply, Pi.single_apply, if_neg hij]
    omega
  · rw [weight_neg', weight_unitVector H hv, neg_zero]

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
