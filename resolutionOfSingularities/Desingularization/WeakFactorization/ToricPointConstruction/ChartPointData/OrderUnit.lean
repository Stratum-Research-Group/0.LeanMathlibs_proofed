import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.SumOfGenerators
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

namespace ChartPointData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : ChartPointData k K}

theorem reducedMonoid_saturated : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ D.reducedMonoid → a ∈ D.reducedMonoid := by
  intro a m hm ha
  obtain ⟨ha1, ha2⟩ := ha
  refine ⟨localizedMonoid_saturated a m hm ha1, fun j hj => ?_⟩
  have h := ha2 j hj
  rw [Pi.smul_apply, nsmul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (by exact_mod_cast h) hm.ne'
  · exact h

private theorem unitVector_and_neg_mem_reducedMonoid (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j)
    (hjF : j ∉ D.freeIndices) : D.unitVector j ∈ D.reducedMonoid ∧ -D.unitVector j ∈ D.reducedMonoid := by
  have hu := unitVector_mem_unitExponents H hj hjF
  have hz := unitVector_apply_freeIndex_of_not_mem H hj hjF
  exact ⟨⟨generatedMonoid_le_localizedMonoid hu.1, hz⟩,
    ⟨neg_mem_localizedMonoid hu, fun j' hj' => by simp [hz j' hj']⟩⟩

private theorem zsmul_projection_unitVector_mem (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) (c : ℤ) :
    c • D.projection (D.unitVector j) ∈ D.reducedMonoid := by
  by_cases hjF : j ∈ D.freeIndices
  · rw [projection_unitVector H hjF, smul_zero]
    exact D.reducedMonoid.zero_mem
  · rw [projection_of_free (unitVector_apply_freeIndex_of_not_mem H hj hjF)]
    obtain ⟨h1, h2⟩ := unitVector_and_neg_mem_reducedMonoid H hj hjF
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c
    · rw [natCast_zsmul]
      exact D.reducedMonoid.nsmul_mem h1 n
    · rw [neg_smul, natCast_zsmul, ← smul_neg]
      exact D.reducedMonoid.nsmul_mem h2 n

theorem neg_projection_unitVector_mem (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : D.IsVariableIndex j) : -D.projection (D.unitVector j) ∈ D.reducedMonoid := by
  simpa using zsmul_projection_unitVector_mem H hj (-1)

theorem exists_order_unit_projection (H : D.Hypotheses) (hsum : ∑ l ∈ D.levels, l = 0) {b : Fin D.chart.dim → ℤ}
    (hb : b ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices) (hbF : ∀ j ∈ D.freeIndices, b j = 0) {y : Fin D.chart.dim → ℤ} (hy : y ∈ D.generatorSet) :
    ∃ N : ℕ, N • (b + D.sumOfGenerators) - D.projection y ∈ D.reducedMonoid := by
  obtain ⟨l, m, hm, h, hh, rfl⟩ : ∃ l, ∃ m ∈ D.weightSlice l, ∃ h ∈ D.weightSlice l, y = m - h := by
    rcases hy with hy | ⟨l, hl, m, hm, rfl⟩
    · exact ⟨0, y, hy, 0, ⟨zero_mem_invertedCone, by simp [ToricChart.weight]⟩, by simp⟩
    · exact ⟨l, m, hm, D.generator l, H.generator_mem l hl, rfl⟩
  have hS := sumOfGenerators_mem_weightSlice_zero H hsum
  have hX : (∑ i, (m i).toNat) • b + (∑ i, (m i).toNat) • D.sumOfGenerators - m + h +
      ∑ j ∈ D.nonInvertedVariables, m j • D.unitVector j ∈ D.weightSlice 0 :=
    blowup_element_mem H hb hb.1 hm hh hS.1 hS.2
  refine ⟨∑ i, (m i).toNat, ?_⟩
  have hRX := mem_reducedMonoid_of_mem_weightSlice_zero (projection_mem_weightSlice H hX)
    (fun j hj => projection_apply_freeIndex H _ hj)
  have hneg : -∑ j ∈ D.nonInvertedVariables, m j • D.projection (D.unitVector j) ∈ D.reducedMonoid := by
    rw [← Finset.sum_neg_distrib]
    refine D.reducedMonoid.sum_mem fun j hj => ?_
    rw [← neg_smul]
    exact zsmul_projection_unitVector_mem H (mem_nonInvertedVariables.mp hj).1 _
  convert D.reducedMonoid.add_mem hRX hneg using 1
  simp only [map_add, map_sub, map_nsmul, map_sum, map_zsmul, projection_of_free hbF, nsmul_add,
    projection_of_free (sumOfGenerators_apply_freeIndex H)]
  abel

theorem boundary_add_sumOfGenerators_mem (H : D.Hypotheses) (hsum : ∑ l ∈ D.levels, l = 0) {b : Fin D.chart.dim → ℤ}
    (hb : b ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices) (hbF : ∀ j ∈ D.freeIndices, b j = 0) : b + D.sumOfGenerators ∈ D.reducedMonoid := by
  have hb0 : b ∈ D.weightSlice 0 := ⟨hb.1, hb.2.1⟩
  have h := add_mem_weightSlice hb0 (sumOfGenerators_mem_weightSlice_zero H hsum)
  rw [add_zero] at h
  refine mem_reducedMonoid_of_mem_weightSlice_zero h fun j hj => ?_
  simp [hbF j hj, sumOfGenerators_apply_freeIndex H j hj]

theorem exists_order_unit (H : D.Hypotheses) (hsum : ∑ l ∈ D.levels, l = 0) {b : Fin D.chart.dim → ℤ}
    (hb : b ∈ D.chart.boundaryExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices) (hbF : ∀ j ∈ D.freeIndices, b j = 0) :
    ∀ a ∈ D.reducedMonoid, ∃ N : ℕ, N • (b + D.sumOfGenerators) - a ∈ D.reducedMonoid := by
  intro a ha
  obtain ⟨⟨u, hu, hau⟩, haF⟩ := id ha
  obtain ⟨n, hn, hcl⟩ := hau
  have claim : ∀ x ∈ AddSubmonoid.closure D.generatorSet,
      ∃ N : ℕ, N • (b + D.sumOfGenerators) - D.projection x ∈ D.reducedMonoid := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact exists_order_unit_projection H hsum hb hbF hy
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N1, h1⟩ := hx
      obtain ⟨N2, h2⟩ := hy
      refine ⟨N1 + N2, ?_⟩
      convert D.reducedMonoid.add_mem h1 h2 using 1
      rw [map_add, add_nsmul]
      abel
  obtain ⟨N, hN⟩ := claim _ hcl
  have hpa : D.projection a = a := projection_of_free haF
  have hpu : D.projection u = u := projection_of_free (unitExponents_apply_freeIndex H hu)
  have hposu : u ∈ D.reducedMonoid :=
    ⟨generatedMonoid_le_localizedMonoid hu.1, unitExponents_apply_freeIndex H hu⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨N, ?_⟩
  convert D.reducedMonoid.add_mem (D.reducedMonoid.add_mem hN (D.reducedMonoid.nsmul_mem hposu (k + 1)))
    (D.reducedMonoid.nsmul_mem ha k) using 1
  rw [map_nsmul, map_add, hpa, hpu]
  simp only [add_nsmul, one_nsmul, nsmul_add]
  abel

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
