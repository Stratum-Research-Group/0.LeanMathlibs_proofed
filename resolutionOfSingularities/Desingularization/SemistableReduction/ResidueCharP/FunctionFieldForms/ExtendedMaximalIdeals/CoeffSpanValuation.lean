import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.CoeffSpanFiniteGeneration
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem coeffSpanFGOfFiniteLevel_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffSpanFGOfFiniteLevel g.vE := by
  intro K _ _ σ R F hR hF hC
  obtain ⟨L₀, hF₀⟩ := (hasCoeffsInFieldOfDefinition_iff_exists_isSeriesOverForm (fieldFormRangeIffIsLevel_of_fieldFormExists fieldFormExists) g F).1 hF
  obtain ⟨A, hAc, hAR, hfrac⟩ : ∃ A : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ A ≤ R ∧
      ∀ (L : FunctionFieldForm g K), IsChartDefinedOverForm L A → ∀ y : L.FormField, L.incl y ∈ R →
        ∃ a : L.restrictSubalgebra A, ∃ u ∈ R, ∃ v ∈ A, L.incl a = v * L.incl y ∧ L.incl y = u * L.incl a := by
    rcases hR with ⟨A, hAc, p, hp, rfl⟩ | hRc
    · refine ⟨A, hAc, fun x hx => mem_localizationAt_of_mem_rankOneBase p hx, fun L hch y hy => ?_⟩
      obtain ⟨a, d, hdA, haA, hdp, hyd⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hp hy
      have hd0 : L.incl d ≠ 0 := fun h0 => hdp (by
        have : (⟨L.incl d, hdA⟩ : A) = 0 := Subtype.ext h0
        rw [this]; exact p.zero_mem)
      refine ⟨⟨a, haA⟩, (L.incl d)⁻¹, inv_mem_localizationAt_rankOneBase (b := ⟨L.incl d, hdA⟩) hdp, L.incl d, hdA, ?_, ?_⟩
      · show L.incl a = _
        rw [← hyd, map_mul, mul_comm]
      · show _ = _ * L.incl a
        rw [← hyd, map_mul, mul_comm (L.incl y), ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    · exact ⟨R, hRc, le_rfl, fun L _ y hy => ⟨⟨y, hy⟩, 1, R.one_mem, 1, R.one_mem, by simp, by simp⟩⟩
  obtain ⟨L, hle, hch, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hAc.1 0
  have hFL : IsSeriesOverForm L F := fun d => RingHom.mem_fieldRange.mp (hle.2 (RingHom.mem_fieldRange.mpr (hF₀ d)))
  refine exists_finite_span_eq_span_range_of_mul_restrict L A R hAc.1 hch hAR (fun d => MvPowerSeries.coeff d F) fun d => ?_
  obtain ⟨y, hy⟩ := hFL d
  obtain ⟨a, u, hu, v, hv, hav, hyu⟩ := hfrac L hch y (hy ▸ hC d)
  refine ⟨a, u, hu, ?_, by rw [← hy]; exact hyu⟩
  rw [hav, hy]
  exact Submodule.smul_mem _ (⟨v, hAR hv⟩ : R) (Submodule.subset_span ⟨d, rfl⟩)

end Desingularization.SemistableReduction.LevelIdeals
