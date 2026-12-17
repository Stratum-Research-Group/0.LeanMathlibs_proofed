import Desingularization.WeakFactorization.ToricPointConstruction.ChartPointData.PointInSpectrum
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

theorem neg_mem_reducedMonoid_of_isUnitIn {q : Fin D.chart.dim → ℤ} (hq : q ∈ D.reducedMonoid) (hU : _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial q)) : -q ∈ D.reducedMonoid := by
  obtain ⟨⟨u, ⟨hu, hu'⟩, hqu⟩, hq0⟩ := hq
  refine ⟨⟨q + u, ⟨hqu, ?_⟩, ?_⟩, fun j hj => ?_⟩
  · rw [FreeFactorSplitting.monomial_add]
    exact isUnitIn_mul hU hu'
  · rw [neg_add_cancel_left]
    exact hu
  · show -q j = 0
    rw [hq0 j hj, neg_zero]

theorem valuation_nonneg_of_weight_eq (H : D.Hypotheses) (ν : (Fin D.chart.dim → ℤ) →+ ℤ) (hν0 : ∀ q ∈ D.reducedMonoid, 0 ≤ ν q)
    (hνU : ∀ q ∈ D.reducedMonoid, _root_.Desingularization.LogRegularModels.IsUnitIn D.point (D.chart.monomial q) → ν q = 0) (hνF : ∀ j ∈ D.freeIndices, ν (D.unitVector j) = 0) :
    ∀ j : Fin D.chart.dim, D.chart.numBoundaryCoords ≤ (j : ℕ) → (j : ℕ) < D.chart.numPolynomialCoords →
      ∀ m ∈ D.chart.exponentCone, D.chart.weight m = D.chart.coordWeight j → 0 ≤ ν (m - Pi.single j 1) := by
  have hloc : ∀ y ∈ D.localizedMonoid, 0 ≤ ν y := by
    intro y hy
    rw [← reducedMonoid_sup_closure_eq H] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubmonoid.mem_sup.1 hy
    clear hy
    have hb0 : ν b = 0 := by
      induction hb using AddSubmonoid.closure_induction with
      | mem z hz =>
        obtain ⟨i, hi, rfl⟩ := hz
        exact hνF i hi
      | zero => exact map_zero ν
      | add x₁ x₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    rw [map_add, hb0, add_zero]
    exact hν0 a ha
  intro j hj1 hj2 m hm hw
  have hvar : D.IsVariableIndex j := ⟨hj1, hj2⟩
  obtain ⟨hlev, -, hnsh, hcw⟩ := H.shift_spec j hvar
  have hmInv : m ∈ D.chart.invertedCone D.invertedIndices := fun i hi _ => hm i hi
  have hcone : m - D.shift j ∈ D.chart.invertedCone D.invertedIndices := by
    rw [sub_eq_add_neg]
    exact add_mem_invertedCone hmInv hnsh
  have hwt : D.chart.weight (m - D.shift j) = D.level j := by
    have e : D.chart.weight (m - D.shift j) = D.chart.weight m - D.chart.weight (D.shift j) := by
      simp only [ToricChart.weight, map_sub]
    rw [e, hw, hcw]
    ring
  have hx : m - D.shift j - D.generator (D.level j) ∈ D.localizedMonoid :=
    generatedMonoid_le_localizedMonoid (generatorSet_subset_generatedMonoid (sub_generator_mem_generatorSet hlev ⟨hcone, hwt⟩))
  have key : m - Pi.single j 1 = (m - D.shift j - D.generator (D.level j)) + -D.unitVector j := by
    simp only [unitVector]
    abel
  by_cases hF : j ∈ D.freeIndices
  · rw [key, map_add, map_neg, hνF j hF, neg_zero, add_zero]
    exact hloc _ hx
  · rw [key]
    exact hloc _ (D.localizedMonoid.add_mem hx (neg_mem_localizedMonoid (unitVector_mem_unitExponents H hvar hF)))

noncomputable def toricPoint [PerfectField k] (H : D.Hypotheses) (hsm : D.chart.IsSmoothAt D.chart.center) {R1 : Subalgebra k K}
    (hR1 : R1 ∈ _root_.Desingularization.LogRegularModels.spec (D.chart.adjoinMonomials (D.weightSlice 0)))
    (hR : D.point ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R1} (idealProduct (fun l R' => _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.weightSlice l)) D.levels))
    (hsum : ∑ l ∈ D.levels, l = 0) (hall : ∀ l : ℤ, ∃ m ∈ D.chart.invertedCone D.invertedIndices, D.chart.weight m = l) :
    ToricPoint D.chart D.point (fun R' => _root_.Desingularization.LogRegularModels.spanIn R' (D.chart.monomial '' D.chart.boundaryWeightProductExponentsOff (D.chart.invertedCone D.invertedIndices) D.invertedIndices D.levels)) where
  faceMonoid := D.reducedMonoid
  freeCoords := D.freeIndices
  freeGenerator := D.unitVector
  faceMonoid_fg := reducedMonoid_fg H
  faceMonoid_saturated := reducedMonoid_saturated
  weight_eq_zero_of_mem := fun q hq => weight_eq_zero_of_mem_localizedMonoid H hq.1
  zeroWeightCone_subset := cone_subset_sup_closure H
  freeCoords_range := fun j hj => isVariableIndex_of_mem_freeIndices hj
  freeGenerator_spec := unitVector_spec H
  faceMonoid_apply_freeCoords := fun q hq => hq.2
  mem_spec := point_mem_spec_monoidAlgebra H hsm hR1 hR
  not_isUnitIn_freeGenerator := fun j hj => ((mem_freeIndices _).1 hj).2
  neg_mem_of_isUnitIn := fun q hq hU => neg_mem_reducedMonoid_of_isUnitIn hq hU
  boundary_radical := exists_order_unit_radical_eq H hsum hall
  valuation_condition := fun ν h0 hU hF => valuation_nonneg_of_weight_eq H ν h0 hU hF

end ChartPointData
end Desingularization.WeakFactorization.ToricPointConstruction
