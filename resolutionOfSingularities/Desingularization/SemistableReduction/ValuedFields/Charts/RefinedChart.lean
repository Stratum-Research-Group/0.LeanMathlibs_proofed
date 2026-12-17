import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.StandardModelRefinement
import Desingularization.SemistableReduction.ValuedFields.Charts.ToricRefinement
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem exists_dual {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}
    {C : MonomialChart w K} (D : ToricRefinement.RefinementData C) (d : C.Index → Derivation k K Ω) (hd : C.IsDual d) (i j : C.Index) (f : K)
    (hf : (f : Ω) = Sum.elim D.x' (Sum.elim C.y C.W) j) :
    d i f = if i = j then Sum.elim D.x' (fun _ => (1 : Ω)) j else 0 := by
  rcases j with j | j
  · have hγ : algebraMap k Ω (D.γ j) ≠ 0 := D.coord_ne j
    have hfx : (f : Ω) = D.x' j := hf
    have hτ : ((D.γ j • f : K) : Ω) = C.parameter (Sum.inl j) := by
      show ((D.γ j • f : K) : Ω) = C.x j
      rw [IntermediateField.coe_smul, Algebra.smul_def, hfx, D.heq j]
    have hf' : f = (D.γ j)⁻¹ • (D.γ j • f) := by
      rw [smul_smul, inv_mul_cancel₀ (D.hγ j), one_smul]
    have h1 := hd i (Sum.inl j) _ hτ
    rw [hf', (d i).map_smul, h1]
    by_cases h : i = Sum.inl j
    · rw [if_pos h, if_pos h]
      show (D.γ j)⁻¹ • C.x j = D.x' j
      rw [Algebra.smul_def, D.heq j, map_inv₀, inv_mul_cancel_left₀ hγ]
    · rw [if_neg h, if_neg h, smul_zero]
  · exact hd i (Sum.inr j) f hf

theorem exists_refined_chart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [IsAlgClosed Ω] (hw : ValuedFieldExtensions.trivialValuation k Ω w)
    (_hT : IsToricChart k Ω w) (hM : IsMonomialValuation k Ω w) : Desingularization.SemistableReduction.RegularModels.ChartExpansion.IsRefinement k Ω w := by
  intro K C Ψ hΨ δ hδ
  have hk := hw.resolve_left fun h => not_exists_chart_of_trivial h C
  obtain ⟨D, hS, hx, hx0⟩ := ToricRefinement.exists_toric_refinement hk C Ψ hΨ δ hδ
  have hLE : C.Dominates D.chart := D.chart_le
  have h4 := (hM K C).2 D.chart hLE
  refine ⟨D.chart, hLE.le, hS, fun g hg => hLE.mono hg, h4.1, h4.2, fun A hA => hA.trans_le hLE, hx, hx0,
    Equiv.refl _, ?_⟩
  exact fun d hd i j f hf => exists_dual D d hd i j f hf

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
