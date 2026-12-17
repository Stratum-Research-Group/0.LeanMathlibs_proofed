import Desingularization.WeakFactorization.ChamberResolution.ChamberDivisors
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {C : Chamber F} {Ch : ToricChart k K} {R1 : Subalgebra k K} {Inv : Finset (Fin Ch.dim)}

theorem IsChamberChartPoint.isUnitIn_monomial (hP : IsChamberChartPoint F C Ch R1 Inv) {R : Subalgebra k K} (hle : R1 ≤ R) {y : Fin Ch.dim → ℤ}
    (h1 : y ∈ Ch.invertedCone Inv) (h2 : -y ∈ Ch.invertedCone Inv) (hw : Ch.weight y = 0) : _root_.Desingularization.LogRegularModels.IsUnitIn R (Ch.monomial y) := by
  have hy : Ch.monomial y ∈ R1 := hP.monomial_mem h1 hw
  have hny : Ch.monomial (-y) ∈ R1 := hP.monomial_mem h2 (by rw [weight_neg, hw, neg_zero])
  have hinv : Ch.monomial (-y) = (Ch.monomial y)⁻¹ := by
    simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]
  refine ⟨hle hy, ?_, ?_⟩
  · simp only [ToricChart.monomial]
    exact Units.ne_zero _
  · rw [← hinv]
    exact hle hny

theorem weight_apply (Ch : ToricChart k K) (x : Fin Ch.dim → ℤ) : Ch.weight x = ∑ j, Ch.coordWeight j * x j := rfl

theorem wall_exponent_properties (hMM : ToricPointMonomialMemIff.{u}) [PerfectField k] (hP : IsChamberChartPoint F C Ch R1 Inv) {R : Subalgebra k K} (hle : R1 ≤ R)
    {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint Ch R D) (hFs : ∀ j ∈ T.freeCoords, j ∉ Inv) (hs : Ch.IsSmoothAt Ch.center) {s : ℤ}
    (hs1 : s = 1 ∨ s = -1) {Nw : ℕ} (hNw : 0 < Nw) {κs : Fin Ch.dim → ℤ} (hκ1 : κs ∈ Ch.invertedCone Inv)
    (hκ2 : -κs ∈ Ch.invertedCone Inv) (hκw : Ch.weight κs = s * Nw)
    (hj0 : ∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ j0 ∈ Inv ∧ 0 < s * Ch.coordWeight j0) ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ)) :
    Ch.weight (s • κs) = Nw ∧ (∀ j ∈ T.freeCoords, (s • κs) j = 0) ∧
      (∀ e ∈ Ch.exponentCone, Nw • e - Ch.weight e • (s • κs) ∈
        (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin Ch.dim))))) ∧
      (∃ j0 : Fin Ch.dim, ((j0 : ℕ) < Ch.numPolynomialCoords ∧ 0 < s * Ch.coordWeight j0 ∨ Ch.numPolynomialCoords ≤ (j0 : ℕ)) ∧
        _root_.Desingularization.LogRegularModels.IsUnitIn R (Ch.monomial (Nw • Pi.single j0 1 - Ch.coordWeight j0 • (s • κs)))) := by
  have hs2 : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hzero : ∀ j : Fin Ch.dim, (j : ℕ) < Ch.numPolynomialCoords → j ∉ Inv → κs j = 0 := by
    intro j hj hjI
    have a : 0 ≤ κs j := hκ1 j hj hjI
    have b : 0 ≤ (-κs) j := hκ2 j hj hjI
    simp only [Pi.neg_apply] at b
    omega
  have hσ : ∀ j : Fin Ch.dim, (j : ℕ) < Ch.numPolynomialCoords → j ∉ Inv → (s • κs) j = 0 := by
    intro j hj hjI
    simp [hzero j hj hjI]
  have hwσ : Ch.weight (s • κs) = Nw := by
    rw [weight_zsmul, hκw, ← mul_assoc, hs2, one_mul]
  refine ⟨hwσ, ?_, ?_, ?_⟩
  · intro j hj
    exact hσ j (T.freeCoords_range j hj).2 (hFs j hj)
  · intro e he
    have hw0 : Ch.weight (Nw • e - Ch.weight e • (s • κs)) = 0 := by
      rw [sub_eq_add_neg, weight_add, weight_neg, weight_nsmul, weight_zsmul, hwσ]
      ring
    have hmem : Nw • e - Ch.weight e • (s • κs) ∈ Ch.invertedCone Inv := by
      intro j hj hjI
      have he' : 0 ≤ e j := he j hj
      have h0 := hσ j hj hjI
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, h0, mul_zero, sub_zero]
      exact mul_nonneg (Int.natCast_nonneg _) he'
    exact (hMM Ch R D T hs _ hw0).1 (hle (hP.monomial_mem hmem hw0))
  · obtain ⟨j0, hj0⟩ := hj0
    refine ⟨j0, ?_, ?_⟩
    · rcases hj0 with ⟨a, _, c⟩ | h
      · exact Or.inl ⟨a, c⟩
      · exact Or.inr h
    · have hne : ∀ j : Fin Ch.dim, (j : ℕ) < Ch.numPolynomialCoords → j ∉ Inv → j ≠ j0 := by
        intro j hj hjI hjj
        subst hjj
        rcases hj0 with ⟨_, b, _⟩ | h
        · exact hjI b
        · omega
      apply hP.isUnitIn_monomial hle
      · intro j hj hjI
        have hk := hzero j hj hjI
        by_cases hj' : j = j0
        · subst hj'
          simp [hk]
        · simp [hj', hk]
      · intro j hj hjI
        have hk := hzero j hj hjI
        simp [hne j hj hjI, hk]
      · rw [sub_eq_add_neg, weight_add, weight_neg, weight_nsmul, weight_zsmul, hwσ, weight_single]
        ring

end

end Desingularization.WeakFactorization.ChamberResolution
