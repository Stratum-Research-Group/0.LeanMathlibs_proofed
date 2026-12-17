import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.SeparableDescentExpansion
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts.SeparableDescent

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem descends_separable (hD : ChartDescent k Ω w) : DescentToStandardChart k Ω w := by
  intro K K' A f τ c' hKK' hAK hEss hfA hτA hfc' C' hC' hmono hsmall hmin
  have hAR : A ≤ C'.R := le_sup_left.trans hC'.1
  have hc'R : c' ∈ C'.R := hC'.1 (le_sup_right (a := A) (Algebra.subset_adjoin rfl))
  have hu0 : (derivative f).eval c' ≠ 0 := hmono.ne_zero
  by_cases hd0 : τ - c' = 0
  · have hτc : c' = τ := (sub_eq_zero.1 hd0).symm
    have hH : henselRoot w A (X + C 1) (-1) (-1) := by
      refine ⟨monic_X_add_C 1, fun i => ?_, A.neg_mem A.one_mem, by simp, by simp, by simp⟩
      rw [coeff_add, coeff_X, coeff_C]
      refine add_mem ?_ ?_ <;> split_ifs <;> first | exact A.one_mem | exact A.zero_mem
    have hden : C'.HasDenominatorsOver (A ⊔ Algebra.adjoin (valuationRing k w) {(-1 : Ω)}) :=
      hC'.mono (sup_le le_sup_left (Algebra.adjoin_le (by
          rintro _ rfl; exact le_sup_left (b := Algebra.adjoin (valuationRing k w) {(-1 : Ω)}) (hτc ▸ hτA))))
        (sup_le hAR (Algebra.adjoin_le (by rintro _ rfl; exact C'.R.neg_mem C'.R.one_mem)))
    have hfull : C'.IsContainedInFull ((X + C (1 : Ω)).eval (-1)) := by
      simp only [eval_add, eval_X, eval_C, neg_add_cancel]; exact C'.zero_mem_fullIdeal
    have hmin1 : C'.IsMinimalOrNormal K A (X + C (1 : Ω)).natDegree (-1) := by
      left
      rw [natDegree_X_add_C]
      exact minpoly.natDegree_pos (isIntegral_one.neg)
    obtain ⟨C, hC⟩ := hD K K' A _ _ _ hKK' hAK hEss hH C' hden hfull hmin1
    exact ⟨C, -1, hC⟩
  exact Desingularization.SemistableReduction.RegularModels.ValuationCharts.SeparableDescent.descends_separable hD hKK' hAK hEss hfA hτA hfc' C' hC' hmono hsmall hmin hd0

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
