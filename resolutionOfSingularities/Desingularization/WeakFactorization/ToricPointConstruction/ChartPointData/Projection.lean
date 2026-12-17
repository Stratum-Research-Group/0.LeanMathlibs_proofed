import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.FreeIndices
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

namespace ChartPointData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (D : ChartPointData k K)

noncomputable def projection : (Fin D.chart.dim → ℤ) →+ (Fin D.chart.dim → ℤ) where
  toFun x := x - ∑ j ∈ D.freeIndices, x j • D.unitVector j
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

variable {D}

theorem projection_apply (x : Fin D.chart.dim → ℤ) : D.projection x = x - ∑ j ∈ D.freeIndices, x j • D.unitVector j := rfl

theorem sum_unitVector_apply_freeIndex (H : D.Hypotheses) (c : Fin D.chart.dim → ℤ) {j0 : Fin D.chart.dim} (hj0 : j0 ∈ D.freeIndices) :
    (∑ j ∈ D.freeIndices, c j • D.unitVector j) j0 = c j0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single j0]
  · rw [Pi.smul_apply, unitVector_self H hj0, smul_eq_mul, mul_one]
  · intro j hj hne
    rw [Pi.smul_apply, unitVector_apply_of_ne H (isVariableIndex_of_mem_freeIndices hj) hj0 (Ne.symm hne), smul_zero]
  · intro h
    exact absurd hj0 h

theorem projection_apply_freeIndex (H : D.Hypotheses) (x : Fin D.chart.dim → ℤ) {j0 : Fin D.chart.dim} (hj0 : j0 ∈ D.freeIndices) :
    D.projection x j0 = 0 := by
  rw [projection_apply, Pi.sub_apply, sum_unitVector_apply_freeIndex H x hj0, sub_self]

theorem projection_of_free {x : Fin D.chart.dim → ℤ} (hx : ∀ j ∈ D.freeIndices, x j = 0) : D.projection x = x := by
  rw [projection_apply, Finset.sum_eq_zero (fun j hj => by rw [hx j hj, zero_smul]), sub_zero]

theorem projection_unitVector (H : D.Hypotheses) {j0 : Fin D.chart.dim} (hj0 : j0 ∈ D.freeIndices) : D.projection (D.unitVector j0) = 0 := by
  rw [projection_apply, Finset.sum_eq_single j0]
  · rw [unitVector_self H hj0, one_smul, sub_self]
  · intro j hj hne
    rw [unitVector_apply_of_ne H (isVariableIndex_of_mem_freeIndices hj0) hj hne, zero_smul]
  · intro h
    exact absurd hj0 h

theorem eq_projection_add_sum (x : Fin D.chart.dim → ℤ) : x = D.projection x + ∑ j ∈ D.freeIndices, x j • D.unitVector j := by
  rw [projection_apply, sub_add_cancel]

theorem sum_mem_invertedCone {ι : Type*} (s : Finset ι) (f : ι → Fin D.chart.dim → ℤ)
    (h : ∀ i ∈ s, f i ∈ D.chart.invertedCone D.invertedIndices) :
    ∑ i ∈ s, f i ∈ D.chart.invertedCone D.invertedIndices := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_invertedCone (D := D))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_invertedCone (h i (Finset.mem_insert_self i s))
      (ih (fun i' hi' => h i' (Finset.mem_insert_of_mem hi')))

private theorem cone_apply {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.chart.invertedCone D.invertedIndices)
    {i : Fin D.chart.dim} (hi : (i : ℕ) < D.chart.numPolynomialCoords) (hinv : i ∉ D.invertedIndices) : 0 ≤ x i := by
  simp only [ToricChart.invertedCone, Set.mem_ofPred_eq] at hx
  exact hx i hi hinv

theorem projection_mem_weightSlice (H : D.Hypotheses) {m : Fin D.chart.dim → ℤ} {l : ℤ} (hm : m ∈ D.weightSlice l) : D.projection m ∈ D.weightSlice l := by
  have hm' : m ∈ D.chart.invertedCone D.invertedIndices ∧ D.chart.weight m = l := hm
  show D.projection m ∈ D.chart.invertedCone D.invertedIndices ∧ D.chart.weight (D.projection m) = l
  constructor
  · simp only [ToricChart.invertedCone, Set.mem_ofPred_eq]
    intro i hi hinv
    by_cases hif : i ∈ D.freeIndices
    · rw [projection_apply_freeIndex H m hif]
    · rw [projection_apply, Pi.sub_apply, Finset.sum_apply]
      have hterm : ∀ j ∈ D.freeIndices, (m j • D.unitVector j) i ≤ 0 := by
        intro j hj
        have hji : i ≠ j := fun h => hif (h ▸ hj)
        obtain ⟨hlev, hsh, -, -⟩ := H.shift_spec j (isVariableIndex_of_mem_freeIndices hj)
        have hmj : 0 ≤ m j := cone_apply hm'.1 (lt_of_mem_freeIndices hj)
          (not_mem_invertedIndices_of_mem_freeIndices H hj)
        have hs : 0 ≤ D.shift j i := cone_apply hsh hi hinv
        have hg : 0 ≤ D.generator (D.level j) i := cone_apply (H.generator_mem _ hlev).1 hi hinv
        simp only [Pi.smul_apply, smul_eq_mul, unitVector, Pi.sub_apply, Pi.single_apply, hji,
          if_false, zero_sub]
        nlinarith [mul_nonneg hmj hs, mul_nonneg hmj hg]
      have h0 : 0 ≤ m i := cone_apply hm'.1 hi hinv
      have hsum := Finset.sum_nonpos hterm
      linarith
  · have hw := hm'.2
    have hu : ∀ j ∈ D.freeIndices, D.chart.weight (m j • D.unitVector j) = 0 := by
      intro j hj
      have h1 := weight_unitVector H (isVariableIndex_of_mem_freeIndices hj)
      simp only [ToricChart.weight] at h1 ⊢
      rw [map_zsmul, h1, smul_zero]
    simp only [ToricChart.weight] at hw hu ⊢
    rw [projection_apply, map_sub, map_sum, Finset.sum_eq_zero hu, sub_zero, hw]

theorem projection_generator (H : D.Hypotheses) {l : ℤ} (hl : l ∈ D.levels) : D.projection (D.generator l) = D.generator l := by
  exact projection_of_free (fun j hj => generator_apply_freeIndex H hl hj)

theorem projection_mem_generatorSet (H : D.Hypotheses) {y : Fin D.chart.dim → ℤ} (hy : y ∈ D.generatorSet) : D.projection y ∈ D.generatorSet := by
  simp only [generatorSet, Set.mem_union, Set.mem_ofPred_eq] at hy ⊢
  rcases hy with hy | ⟨l, hl, m, hm, rfl⟩
  · exact Or.inl (projection_mem_weightSlice H hy)
  · exact Or.inr ⟨l, hl, D.projection m, projection_mem_weightSlice H hm,
      by rw [map_sub, projection_generator H hl]⟩

theorem projection_mem_generatedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.generatedMonoid) : D.projection x ∈ D.generatedMonoid := by
  simp only [generatedMonoid,
    _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation] at hx ⊢
  obtain ⟨n, hn, hnx⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [← map_nsmul]
  have hcl : AddSubmonoid.closure D.generatorSet ≤ (AddSubmonoid.closure D.generatorSet).comap D.projection := by
    rw [AddSubmonoid.closure_le]
    intro y hy
    exact AddSubmonoid.subset_closure (projection_mem_generatorSet H hy)
  exact hcl hnx

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
