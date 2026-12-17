import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.ChartPointData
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

theorem isVariableIndex_of_mem_freeIndices {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices) : D.IsVariableIndex j := by
  exact (D.mem_freeIndices.1 hj).1

theorem lt_of_mem_freeIndices {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices) : (j : ℕ) < D.chart.numPolynomialCoords := by
  exact (isVariableIndex_of_mem_freeIndices hj).2

theorem generator_apply_freeIndex (H : D.Hypotheses) {l : ℤ} (hl : l ∈ D.levels) {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices) : D.generator l j = 0 := by
  have hjv := isVariableIndex_of_mem_freeIndices hj
  have hjn := not_mem_invertedIndices_of_mem_freeIndices H hj
  have hjlt : (j : ℕ) < D.chart.numPolynomialCoords := hjv.2
  have hg := H.generator_mem l hl
  have hge : 0 ≤ D.generator l j := hg.1 j hjlt hjn
  by_contra hne
  have hpos : 1 ≤ D.generator l j := by omega
  obtain ⟨hlev, hsh, -, -⟩ := H.shift_spec j hjv
  have hgl := H.generator_mem _ hlev
  refine (D.mem_freeIndices.1 hj).2 (isUnitIn_monomial_unitVector H hjv ?_)
  have hm : -D.unitVector j + D.generator l ∈ D.weightSlice l := by
    refine ⟨?_, ?_⟩
    · intro i hi hin
      have h1 : 0 ≤ D.shift j i := hsh i hi hin
      have h2 : 0 ≤ D.generator (D.level j) i := hgl.1 i hi hin
      have h3 : 0 ≤ D.generator l i := hg.1 i hi hin
      simp only [unitVector, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same]
        omega
      · simp only [Pi.single_apply, hij, if_false]
        omega
    · have hw := weight_unitVector H hjv
      have h4 := hg.2
      simp only [ToricChart.weight] at hw h4 ⊢
      rw [map_add, map_neg, hw, h4]
      simp
  simpa using sub_generator_mem_generatorSet hl hm

theorem shift_apply_freeIndex (H : D.Hypotheses) {j j' : Fin D.chart.dim} (hj : D.IsVariableIndex j) (hj' : j' ∈ D.freeIndices) : D.shift j j' = 0 := by
  obtain ⟨-, h1, h2, -⟩ := H.shift_spec j hj
  exact unit_coord_eq_zero h1 h2 (lt_of_mem_freeIndices hj') (not_mem_invertedIndices_of_mem_freeIndices H hj')

theorem unitVector_self (H : D.Hypotheses) {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices) : D.unitVector j j = 1 := by
  have hjv := isVariableIndex_of_mem_freeIndices hj
  have hlev := (H.shift_spec j hjv).1
  have hs := shift_apply_freeIndex H hjv hj
  have hg := generator_apply_freeIndex H hlev hj
  simp [unitVector, hs, hg]

theorem unitVector_apply_of_ne (H : D.Hypotheses) {j j' : Fin D.chart.dim} (hj : D.IsVariableIndex j) (hj' : j' ∈ D.freeIndices) (hne : j' ≠ j) :
    D.unitVector j j' = 0 := by
  have hlev := (H.shift_spec j hj).1
  have hs := shift_apply_freeIndex H hj hj'
  have hg := generator_apply_freeIndex H hlev hj'
  simp [unitVector, hne, hs, hg]

theorem unitVector_apply_freeIndex (H : D.Hypotheses) {j j' : Fin D.chart.dim} (hj : j ∈ D.freeIndices) (hj' : j' ∈ D.freeIndices) :
    D.unitVector j j' = if j = j' then 1 else 0 := by
  split_ifs with h
  · subst h
    exact unitVector_self H hj
  · exact unitVector_apply_of_ne H (isVariableIndex_of_mem_freeIndices hj) hj' (Ne.symm h)

theorem weight_eq_zero_of_mem_generatedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.generatedMonoid) : D.chart.weight x = 0 := by
  have hker : AddSubmonoid.closure D.generatorSet ≤ AddMonoidHom.mker D.chart.weightHom := by
    rw [AddSubmonoid.closure_le]
    rintro y (hy | ⟨l, hl, m, hm, rfl⟩)
    · rw [SetLike.mem_coe, AddMonoidHom.mem_mker]
      exact hy.2
    · rw [SetLike.mem_coe, AddMonoidHom.mem_mker, map_sub]
      have h1 : D.chart.weight m = l := hm.2
      have h2 : D.chart.weight (D.generator l) = l := (H.generator_mem l hl).2
      simp only [ToricChart.weight] at h1 h2
      rw [h1, h2, sub_self]
  have hx' := hx
  unfold generatedMonoid at hx'
  obtain ⟨n, hn, hnx⟩ := (_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation).1 hx'
  have h := hker hnx
  rw [AddMonoidHom.mem_mker, map_nsmul, nsmul_eq_mul] at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

def halfSpace (j : Fin D.chart.dim) : AddSubmonoid (Fin D.chart.dim → ℤ) where
  carrier := {x | 0 ≤ x j}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : 0 ≤ a j) (hb : 0 ≤ b j) => show 0 ≤ (a + b) j from add_nonneg ha hb

theorem mem_halfSpace {j : Fin D.chart.dim} {x : Fin D.chart.dim → ℤ} : x ∈ halfSpace j ↔ 0 ≤ x j := by
  exact Iff.rfl

theorem nonneg_of_mem_generatedMonoid (H : D.Hypotheses) {x : Fin D.chart.dim → ℤ} (hx : x ∈ D.generatedMonoid) {j : Fin D.chart.dim} (hj : j ∈ D.freeIndices) : 0 ≤ x j := by
  have hjn := not_mem_invertedIndices_of_mem_freeIndices H hj
  have hjlt := lt_of_mem_freeIndices hj
  have hcl : AddSubmonoid.closure D.generatorSet ≤ halfSpace j := by
    rw [AddSubmonoid.closure_le]
    rintro y (hy | ⟨l, hl, m, hm, rfl⟩)
    · exact hy.1 j hjlt hjn
    · show 0 ≤ (m - D.generator l) j
      rw [Pi.sub_apply, generator_apply_freeIndex H hl hj, sub_zero]
      exact hm.1 j hjlt hjn
  have hx' := hx
  unfold generatedMonoid at hx'
  obtain ⟨n, hn, hnx⟩ := (_root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation).1 hx'
  have h := mem_halfSpace.1 (hcl hnx)
  rw [Pi.smul_apply, nsmul_eq_mul] at h
  by_contra hc
  replace hc : x j < 0 := lt_of_not_ge hc
  have : (n : ℤ) * x j < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hn) hc
  omega

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
