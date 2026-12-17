import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CoefficientSpan
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem coeffSpanFGOfFiniteLevel_groundValuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.CoeffSpanFGOfFiniteLevel g.vE := by
  intro K _ _ σ R F hR hF hC
  obtain ⟨L₀, hF₀⟩ := (Desingularization.SemistableReduction.LevelSubrings.hasCoeffsInFieldOfDefinition_iff_exists_seriesIsOfLevel (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rangeEmbeddingIsFiniteSubfieldCorrespondence_of_existsForm Desingularization.SemistableReduction.LevelSubrings.existsForm) g F).1 hF
  obtain ⟨A, hAc, hAR, hfrac⟩ : ∃ A : Subalgebra g.vE.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ A ≤ R ∧
      ∀ (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K), Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A → ∀ y : L.formField, L.incl y ∈ R →
        ∃ a : L.comapSubalgebra A, ∃ u ∈ R, ∃ v ∈ A, L.incl a = v * L.incl y ∧ L.incl y = u * L.incl a := by
    rcases hR with ⟨A, hAc, p, hp, rfl⟩ | hRc
    · refine ⟨A, hAc, fun x hx => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra p hx, fun L hch y hy => ?_⟩
      obtain ⟨a, d, hdA, haA, hdp, hyd⟩ := L.exists_mul_eq_of_mem_comapSubalgebra_localizationAt A hch hp hy
      have hd0 : L.incl d ≠ 0 := fun h0 => hdp (by
        have : (⟨L.incl d, hdA⟩ : A) = 0 := Subtype.ext h0
        rw [this]; exact p.zero_mem)
      refine ⟨⟨a, haA⟩, (L.incl d)⁻¹, Desingularization.SemistableReduction.LevelSubrings.inv_mem_localizationAt_of_not_mem_ideal (b := ⟨L.incl d, hdA⟩) hdp, L.incl d, hdA, ?_, ?_⟩
      · show L.incl a = _
        rw [← hyd, map_mul, mul_comm]
      · show _ = _ * L.incl a
        rw [← hyd, map_mul, mul_comm (L.incl y), ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    · exact ⟨R, hRc, le_rfl, fun L _ y hy => ⟨⟨y, hy⟩, 1, R.one_mem, 1, R.one_mem, by simp, by simp⟩⟩
  obtain ⟨L, hle, hch, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ A hAc.1 0
  have hFL : Desingularization.SemistableReduction.LevelSubrings.SeriesIsOfLevel L F := fun d =>
    RingHom.mem_fieldRange.mp (hle.2 (RingHom.mem_fieldRange.mpr (hF₀ d)))
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_finite_span_eq_span_range_of_isChartDefinedOver L A R hAc.1 hch hAR (fun d => MvPowerSeries.coeff d F) fun d => ?_
  obtain ⟨y, hy⟩ := hFL d
  obtain ⟨a, u, hu, v, hv, hav, hyu⟩ := hfrac L hch y (hy ▸ hC d)
  refine ⟨a, u, hu, ?_, by rw [← hy]; exact hyu⟩
  rw [hav, hy]
  exact Submodule.smul_mem _ (⟨v, hAR hv⟩ : R) (Submodule.subset_span ⟨d, rfl⟩)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
