import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.FiniteGeneration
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

def sumOfGenerators : Fin D.chart.dim → ℤ := ∑ l ∈ D.levels, D.generator l

noncomputable def nonInvertedVariables : Finset (Fin D.chart.dim) := by classical exact Finset.univ.filter fun j => D.IsVariableIndex j ∧ j ∉ D.invertedIndices

variable {D}

theorem mem_nonInvertedVariables {j : Fin D.chart.dim} : j ∈ D.nonInvertedVariables ↔ D.IsVariableIndex j ∧ j ∉ D.invertedIndices := by
  unfold nonInvertedVariables
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem sumOfGenerators_mem_weightSlice_zero (H : D.Hypotheses) (hsum : ∑ l ∈ D.levels, l = 0) : D.sumOfGenerators ∈ D.weightSlice 0 := by
  have key : ∀ s : Finset ℤ, s ⊆ D.levels → (∑ l ∈ s, D.generator l) ∈ D.weightSlice (∑ l ∈ s, l) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact ⟨zero_mem_invertedCone, by simp [ToricChart.weight]⟩
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact add_mem_weightSlice (H.generator_mem a (hs (Finset.mem_insert_self a s)))
        (ih fun x hx => hs (Finset.mem_insert_of_mem hx))
  have h := key D.levels subset_rfl
  rw [hsum] at h
  exact h

theorem sumOfGenerators_apply_freeIndex (H : D.Hypotheses) : ∀ j ∈ D.freeIndices, D.sumOfGenerators j = 0 := by
  intro j hj
  unfold sumOfGenerators
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => generator_apply_freeIndex H hl hj

theorem generator_le_sumOfGenerators (H : D.Hypotheses) {l : ℤ} (hl : l ∈ D.levels) {i : Fin D.chart.dim} (hi : (i : ℕ) < D.chart.numPolynomialCoords) (hi' : i ∉ D.invertedIndices) :
    D.generator l i ≤ D.sumOfGenerators i := by
  unfold sumOfGenerators
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun l' => D.generator l' i) (fun l' hl' => (H.generator_mem l' hl').1 i hi hi') hl

theorem unitVector_apply_freeIndex_of_not_mem (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) (hjF : j ∉ D.freeIndices) : ∀ j' ∈ D.freeIndices, D.unitVector j j' = 0 := by
  intro j' hj'
  exact unitVector_apply_of_ne H hj hj' fun h => hjF (h ▸ hj')

theorem unitVector_mem_unitExponents (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) (hjF : j ∉ D.freeIndices) : D.unitVector j ∈ D.unitExponents := by
  refine ⟨generatorSet_subset_generatedMonoid (unitVector_mem_generatorSet H hj), ?_⟩
  by_contra hne
  exact hjF (D.mem_freeIndices.mpr ⟨hj, hne⟩)

theorem mem_reducedMonoid_of_mem_weightSlice_zero {m : Fin D.chart.dim → ℤ} (hm : m ∈ D.weightSlice 0) (hF : ∀ j ∈ D.freeIndices, m j = 0) : m ∈ D.reducedMonoid := by
  exact ⟨generatedMonoid_le_localizedMonoid
    (generatorSet_subset_generatedMonoid (mem_generatorSet_of_mem_weightSlice_zero hm)), hF⟩

theorem blowup_element_mem (H : D.Hypotheses) {b m h : Fin D.chart.dim → ℤ} (hb : b ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices)
    (hbP : b ∈ D.chart.invertedCone D.invertedIndices) {l : ℤ} (hm : m ∈ D.weightSlice l) (hh : h ∈ D.weightSlice l)
    (hmS : D.sumOfGenerators ∈ D.chart.invertedCone D.invertedIndices) (hmS0 : D.chart.weight D.sumOfGenerators = 0) :
    let N : ℕ := ∑ i, (m i).toNat
    N • b + N • D.sumOfGenerators - m + h + ∑ j ∈ D.nonInvertedVariables, m j • D.unitVector j ∈ D.weightSlice 0 := by
  intro N
  simp only [ToricChart.boundaryExponentsOff, Set.mem_ofPred_eq] at hb
  obtain ⟨-, hbw, hbpos⟩ := hb
  obtain ⟨hmC, hmw⟩ := hm
  obtain ⟨hhC, hhw⟩ := hh
  have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  refine ⟨?_, ?_⟩
  · intro i hi hi'
    have hS : 0 ≤ D.sumOfGenerators i := hmS i hi hi'
    have hbi : 0 ≤ b i := hbP i hi hi'
    have hhi : 0 ≤ h i := hhC i hi hi'
    have hg : ∀ j ∈ D.nonInvertedVariables,
        m j * D.unitVector j i = (if j = i then m j else 0) - m j * D.generator (D.level j) i := by
      intro j hj
      have hjv := (mem_nonInvertedVariables.mp hj).1
      obtain ⟨-, hs1, hs2, -⟩ := H.shift_spec j hjv
      have h0 : D.shift j i = 0 := unit_coord_eq_zero hs1 hs2 hi hi'
      simp only [unitVector, Pi.sub_apply, h0, sub_zero, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp [mul_sub]
      · have : i ≠ j := fun e => hji e.symm
        simp [hji, this]
    have hsum : (∑ j ∈ D.nonInvertedVariables, m j • D.unitVector j) i =
        (if i ∈ D.nonInvertedVariables then m i else 0) -
          ∑ j ∈ D.nonInvertedVariables, m j * D.generator (D.level j) i := by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl hg, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    have hbound : ∑ j ∈ D.nonInvertedVariables, m j * D.generator (D.level j) i ≤ (N : ℤ) * D.sumOfGenerators i := by
      calc ∑ j ∈ D.nonInvertedVariables, m j * D.generator (D.level j) i
          ≤ ∑ j ∈ D.nonInvertedVariables, ((m j).toNat : ℤ) * D.sumOfGenerators i := by
            apply Finset.sum_le_sum
            intro j hj
            have hjv := (mem_nonInvertedVariables.mp hj).1
            have hl := (H.shift_spec j hjv).1
            have h0 : 0 ≤ D.generator (D.level j) i := (H.generator_mem _ hl).1 i hi hi'
            have h1 : D.generator (D.level j) i ≤ D.sumOfGenerators i := generator_le_sumOfGenerators H hl hi hi'
            have h2 : (0 : ℤ) ≤ (m j).toNat := Nat.cast_nonneg _
            calc m j * D.generator (D.level j) i ≤ ((m j).toNat : ℤ) * D.generator (D.level j) i :=
                  mul_le_mul_of_nonneg_right (Int.self_le_toNat _) h0
              _ ≤ ((m j).toNat : ℤ) * D.sumOfGenerators i := mul_le_mul_of_nonneg_left h1 h2
        _ = (∑ j ∈ D.nonInvertedVariables, ((m j).toNat : ℤ)) * D.sumOfGenerators i := by rw [Finset.sum_mul]
        _ ≤ (N : ℤ) * D.sumOfGenerators i := by
            apply mul_le_mul_of_nonneg_right _ hS
            have : (N : ℤ) = ∑ j, ((m j).toNat : ℤ) := by simp [N]
            rw [this]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have hmN : m i ≤ (N : ℤ) := by
      have : (N : ℤ) = ∑ j, ((m j).toNat : ℤ) := by simp [N]
      rw [this]
      exact (Int.self_le_toNat _).trans
        (Finset.single_le_sum (f := fun j => ((m j).toNat : ℤ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    have hNb : 0 ≤ (N : ℤ) * b i := mul_nonneg hN hbi
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    rw [hsum]
    split_ifs with hiv
    · linarith
    · have hib : (i : ℕ) < D.chart.numBoundaryCoords := by
        by_contra hc
        push Not at hc
        exact hiv (mem_nonInvertedVariables.mpr ⟨⟨hc, hi⟩, hi'⟩)
      have hb1 : 1 ≤ b i := hbpos i hib hi'
      have : (N : ℤ) ≤ (N : ℤ) * b i := by nlinarith
      linarith
  · have hu : ∀ j ∈ D.nonInvertedVariables, D.chart.weight (m j • D.unitVector j) = 0 := by
      intro j hj
      have hjv := (mem_nonInvertedVariables.mp hj).1
      simp only [ToricChart.weight, map_zsmul] at *
      rw [show D.chart.weightHom (D.unitVector j) = 0 from weight_unitVector H hjv, smul_zero]
    simp only [ToricChart.weight] at hbw hmS0 hmw hhw hu ⊢
    rw [map_add, map_add, map_sub, map_add, map_nsmul, map_nsmul, hbw, hmS0, hmw, hhw, map_sum,
      Finset.sum_eq_zero hu]
    simp

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
