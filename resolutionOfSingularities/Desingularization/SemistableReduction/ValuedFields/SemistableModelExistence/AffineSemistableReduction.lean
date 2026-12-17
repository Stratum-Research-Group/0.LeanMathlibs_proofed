import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.SemistableReductionExistence
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem affine_semistableReduction {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} :
    AffineChartGluing.AffineChartConditions k Ω w := by
  refine ⟨fun l hl => ?_, fun l A U hA hU => ?_, fun K A hA => hA.essFiniteType, fun A U g hg => ?_,
    fun K C a b ha hb => ha.div hb⟩
  · obtain ⟨A, hA, -⟩ := exists_isAffine (w := w) l hl.1 ∅ (by simp)
    exact ⟨A, hA⟩
  · have h := hA.sup_adjoin {U} (by simpa using hU)
    simpa only [Finset.coe_singleton] using h
  · obtain ⟨P, hP, rfl⟩ := mem_sup_adjoin_singleton.1 hg
    exact ⟨P, hP, rfl⟩

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
