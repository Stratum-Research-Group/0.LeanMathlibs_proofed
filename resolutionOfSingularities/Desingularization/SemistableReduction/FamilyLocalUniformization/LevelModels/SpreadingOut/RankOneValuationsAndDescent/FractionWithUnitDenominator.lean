import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraNormal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.UnitDenominatorFractions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartDefinedOverAdjoin
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FractionWithNumerator
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K)

theorem embedding_mem_adjoin_image (σ : Set L.formField) {b : L.formField} (hb : b ∈ Algebra.adjoin kk σ) :
    L.incl b ∈ Algebra.adjoin g.vE.integer (L.incl '' σ) := by
  induction hb using Algebra.adjoin_induction with
  | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
  | algebraMap c => rw [L.compat]; exact Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one _ (g.valuation_algebraMap_le_one c)
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

theorem baseChangeSubalgebra_adjoin (σ : Set L.formField) :
    L.baseChangeSubalgebra (Algebra.adjoin kk σ) = Algebra.adjoin g.vE.integer (L.incl '' σ) :=
  le_antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_le L fun _ hb => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_adjoin_image L σ hb)
    (Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin))

theorem embedding_mem_of_mem_subfieldIntegers {R : Subalgebra g.vE.integer K} {y : L.formField} (hy : y ∈ L.subfieldIntegers) : L.incl y ∈ R := by
  obtain ⟨x, _, hx1, e⟩ := hy
  rw [e]; exact Desingularization.SemistableReduction.LevelSubrings.algebraMap_mem_subalgebra_of_valuation_le_one _ hx1

def IsFractionWithUnitDenominator (B : Subalgebra kk L.formField) (x : L.formField) : Prop := ∃ a ∈ B, ∃ u ∈ B, u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ x = a / u

variable {L}

theorem IsFractionWithUnitDenominator.exists_eq_div_unit {B : Subalgebra kk L.formField} {x : L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B x) :
    ∃ a ∈ B, ∃ u ∈ B, u ∈ L.subfieldIntegers ∧ u⁻¹ ∈ L.subfieldIntegers ∧ u ≠ 0 ∧ x = a / u := by
  obtain ⟨a, ha, u, hu, h1, h2, e⟩ := h
  by_cases h0 : u = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, L.one_mem_subfieldIntegers, by rw [inv_one]; exact L.one_mem_subfieldIntegers, one_ne_zero,
      by rw [e, h0]; simp⟩
  · exact ⟨a, ha, u, hu, h1, h2, h0, e⟩

theorem IsFractionWithUnitDenominator.of_mem {B : Subalgebra kk L.formField} {x : L.formField} (h : x ∈ B) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B x :=
  ⟨x, h, 1, one_mem _, L.one_mem_subfieldIntegers, by rw [inv_one]; exact L.one_mem_subfieldIntegers, by rw [div_one]⟩

theorem IsFractionWithUnitDenominator.add {B : Subalgebra kk L.formField} {x y : L.formField} (hx : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B x) (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B y) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B (x + y) := by
  obtain ⟨a, ha, u, hu, h1, h2, h0, rfl⟩ := hx.exists_eq_div_unit
  obtain ⟨b, hb, w, hw, k1, k2, k0, rfl⟩ := hy.exists_eq_div_unit
  exact ⟨a * w + b * u, add_mem (mul_mem ha hw) (mul_mem hb hu), u * w, mul_mem hu hw,
    L.mul_mem_subfieldIntegers h1 k1, by rw [mul_inv]; exact L.mul_mem_subfieldIntegers h2 k2, by field_simp⟩

theorem IsFractionWithUnitDenominator.mul {B : Subalgebra kk L.formField} {x y : L.formField} (hx : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B x) (hy : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B y) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B (x * y) := by
  obtain ⟨a, ha, u, hu, h1, h2, h0, rfl⟩ := hx.exists_eq_div_unit
  obtain ⟨b, hb, w, hw, k1, k2, k0, rfl⟩ := hy.exists_eq_div_unit
  exact ⟨a * b, mul_mem ha hb, u * w, mul_mem hu hw, L.mul_mem_subfieldIntegers h1 k1,
    by rw [mul_inv]; exact L.mul_mem_subfieldIntegers h2 k2, by field_simp⟩

theorem IsFractionWithUnitDenominator.mono {B B' : Subalgebra kk L.formField} (h : B ≤ B') {x : L.formField} (hx : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B x) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B' x := by
  obtain ⟨a, ha, u, hu, h1, h2, e⟩ := hx
  exact ⟨a, h ha, u, h hu, h1, h2, e⟩

theorem baseChangeSubalgebra_fg_isChartDefinedOver_of_fg {B : Subalgebra kk L.formField} (hB : B.FG) (hO : ∀ y ∈ L.subfieldIntegers, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator L B y) :
    (L.baseChangeSubalgebra B).FG ∧ Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L (L.baseChangeSubalgebra B) ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra (L.baseChangeSubalgebra B)) B := by
  obtain ⟨σ, hσ⟩ := hB
  have e : L.baseChangeSubalgebra B = Algebra.adjoin g.vE.integer (L.incl '' (σ : Set L.formField)) := by
    rw [← hσ, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.baseChangeSubalgebra_adjoin]
  obtain ⟨h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L σ
  classical
  refine ⟨?_, by rw [e]; exact h1, ?_⟩
  · rw [e]
    exact ⟨σ.image L.incl, by rw [Finset.coe_image]⟩
  · intro x
    rw [e, h2]
    constructor
    · intro hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with hy | hy
        · exact hO y hy
        · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator.of_mem (by rw [← hσ]; exact Algebra.subset_adjoin hy)
      | algebraMap c => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator.of_mem (B.algebraMap_mem c)
      | add y z _ _ hy hz => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator.add hy hz
      | mul y z _ _ hy hz => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsFractionWithUnitDenominator.mul hy hz
    · rintro ⟨a, ha, u, _, _, hui, rfl⟩
      rw [div_eq_mul_inv]
      refine mul_mem ?_ (Algebra.subset_adjoin (Or.inl hui))
      rw [← hσ] at ha
      exact Algebra.adjoin_mono Set.subset_union_right ha

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
