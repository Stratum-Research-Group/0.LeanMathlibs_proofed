import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.BoundaryOrderUnit
import Desingularization.WeakFactorization.FreeFactorSplitting.ChartOfWeightKernelFace
import Desingularization.WeakFactorization.GoodToricPoint.UnitsInAdjoin
import Desingularization.SemistableReduction.SeriesFamilies.NormalizedBlowupChart
import Desingularization.SemistableReduction.SeriesFamilies.LatticeFiberRepresentatives
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointConstruction
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.SemistableReduction.BirationalAlgebra

universe u

namespace ChartPointData
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {D : ChartPointData k K}

theorem monomial_sum (s : Finset ℤ) (f : ℤ → Fin D.chart.dim → ℤ) : D.chart.monomial (∑ l ∈ s, f l) = ∏ l ∈ s, D.chart.monomial (f l) := by
  simp only [ToricChart.monomial, ofAdd_sum, map_prod, Units.coe_prod]

theorem exists_blowup_data {R1 : Subalgebra k K}
    (hR : D.point ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R1} (idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels)) :
    ∃ j ∈ idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels R1, j ≠ 0 ∧
      ∃ N, N = _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R1 : Set K) ∪
        (fun f => f / j) '' idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels R1)) ∧
      D.point ∈ _root_.Desingularization.LogRegularModels.spec N ∧ _root_.Desingularization.LogRegularModels.Dominates D.point R1 := by
  obtain ⟨R, hRmem, j, hj, hj0, A, hA, hspec, hdom⟩ := hR
  rw [Set.mem_singleton_iff] at hRmem
  subst hRmem
  exact ⟨j, hj, hj0, A, hA, hspec, hdom⟩

theorem hypotheses_of {R1 : Subalgebra k K} (hinv : ∀ j ∈ D.invertedIndices, (j : ℕ) < D.chart.numPolynomialCoords)
    (hκ : ∀ j, D.IsVariableIndex j → D.level j ∈ D.levels ∧ D.shift j ∈ D.chart.invertedCone D.invertedIndices ∧ -D.shift j ∈ D.chart.invertedCone D.invertedIndices ∧
      D.chart.coordWeight j = D.level j + D.chart.weight (D.shift j))
    (hg : ∀ l ∈ D.levels, D.generator l ∈ D.chart.invertedCone D.invertedIndices ∧ D.chart.weight (D.generator l) = l ∧
      _root_.Desingularization.LogRegularModels.spanIn D.point (D.chart.monomial '' D.weightSlice l) = _root_.Desingularization.LogRegularModels.spanIn D.point {D.chart.monomial (D.generator l)})
    (hR1 : R1 ∈ _root_.Desingularization.LogRegularModels.spec (D.chart.adjoinMonomials (D.weightSlice 0)))
    (hR : D.point ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R1} (idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels)) : D.Hypotheses := by
  obtain ⟨R, hRmem, j, -, -, A, hA, hspec, hdom⟩ := hR
  rw [Set.mem_singleton_iff] at hRmem
  subst hRmem
  refine ⟨hinv, fun l hl => ⟨(hg l hl).1, (hg l hl).2.1⟩, ?_, hκ, ?_, ?_⟩
  · intro l hl m hm
    have h1 : D.chart.monomial m ∈ _root_.Desingularization.LogRegularModels.spanIn D.point
        (D.chart.monomial '' D.weightSlice l) := Submodule.subset_span ⟨m, hm, rfl⟩
    rw [(hg l hl).2.2] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h1
    have hsplit : D.chart.monomial (m - D.generator l) * D.chart.monomial (D.generator l) =
        D.chart.monomial m := by
      simp only [ToricChart.monomial, ← Units.val_mul, ← map_mul, ← ofAdd_add, sub_add_cancel]
    have hne : D.chart.monomial (D.generator l) ≠ 0 := Units.ne_zero _
    have heq : D.chart.monomial (m - D.generator l) = (a : K) := by
      apply mul_right_cancel₀ hne
      rw [hsplit, ← ha]
      rfl
    rw [heq]
    exact a.2
  · intro m hm
    apply hdom.1
    apply Localizations.le_of_mem_spec hR1
    exact Algebra.subset_adjoin (Or.inr ⟨m, hm, rfl⟩)
  · intro x n hn hx
    obtain ⟨p, hp, hpt⟩ := hspec
    have hclosed : ∀ y : K, IsIntegral A y → y ∈ A := by
      intro y hy
      subst hA
      exact SemistableReduction.BallFamilies.TorificationBlowupPreservesGood.mem_normalization_of_isIntegral _ hy
    have hpow : IsIntegral D.point (D.chart.monomial x ^ n) := by
      have : IsIntegral D.point (algebraMap D.point K ⟨_, hx⟩) := isIntegral_algebraMap
      simpa using this
    have hint : IsIntegral D.point (D.chart.monomial x) := IsIntegral.of_pow hn hpow
    rw [hpt] at hint ⊢
    exact SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_of_isIntegral hp hclosed _ hint

theorem cone_subset_sup_closure (H : D.Hypotheses) :
    D.chart.zeroWeightCone ⊆ ((D.reducedMonoid ⊔ AddSubmonoid.closure (D.unitVector '' (D.freeIndices : Set (Fin D.chart.dim)))) : AddSubmonoid (Fin D.chart.dim → ℤ)) := by
  rw [reducedMonoid_sup_closure_eq H]
  intro x hx
  exact generatedMonoid_le_localizedMonoid
    (generatorSet_subset_generatedMonoid (Or.inl ⟨fun j hj _ => hx.1 j hj, hx.2⟩))

theorem unitVector_spec (H : D.Hypotheses) : ∀ j ∈ D.freeIndices, D.chart.weight (D.unitVector j) = 0 ∧ D.unitVector j j = 1 ∧ ∀ j' ∈ D.freeIndices, j' ≠ j → D.unitVector j j' = 0 := by
  intro j hj
  have hv := isVariableIndex_of_mem_freeIndices hj
  exact ⟨weight_unitVector H hv, unitVector_self H hj, fun j' hj' hne => unitVector_apply_of_ne H hv hj' hne⟩

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
