import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.BlowupChartData
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem dominates_of_dominates_of_le {C Q R' W : Subalgebra g.vE.integer K} (hQ : Q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec C) (hR' : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R')
    (hC : C ≤ R') (hW : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra W) (h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W Q) (h2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R') :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' Q := by
  obtain ⟨Q1, ⟨hQ1, hd1⟩, -⟩ := (specLocalization_rankOneBase g).centre hR' hC
  have hu := (specLocalization_rankOneBase g).centre hW (hC.trans h2.1)
  have e : Q1 = Q := hu.unique ⟨hQ1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.dominates_trans hd1 h2⟩ ⟨hQ, h1⟩
  rw [← e]
  exact hd1
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

theorem exists_mem_normalizedBlowup_model_dominated (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍)
    {R' : Subalgebra g.vE.integer K} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) :
    ∃ S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R') S' := by
  obtain ⟨R, hR, j, hj, hj0, affineChart, hA0, hspec, hdom⟩ := id hR'
  obtain ⟨d, hRd⟩ := exists_blowupChartData_mem_spec h𝔍 hD hR
  obtain ⟨t, ht, ht0, hN⟩ := (d.mem_normalizedBlowup_and_chart_le_iff hX).1 ⟨hR', (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd).trans hdom.1⟩
  have hloc := ((specLocalization_rankOneBase g).spec_iff.1 hN).1
  have hle : d.levelBlowupChart t ≤ L.restrictSubalgebra R' := fun b hb =>
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hN (d.baseChangeBlowupChart_le_blowupChart t (inclusion_mem_baseChangeSubalgebra L hb))
  obtain ⟨S', ⟨h1, h2⟩, -⟩ := (specLocalization_discreteSubfield L).centre (isLocalSubalgebra_restrictSubalgebra L hloc) hle
  exact ⟨S', (d.mem_normalizedBlowup_and_restrict_le_iff.2 ⟨t, ht, ht0, h1⟩).1, h2⟩

theorem exists_restrictSubalgebra_dominates_of_mem_model (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍)
    {S' : Subalgebra L.valuation.integer L.FormField} (hS' : S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍) :
    ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (L.restrictSubalgebra R') S' := by
  obtain ⟨S, hS, j, hj, hj0, B0, hB0, hspec, hdom⟩ := id hS'
  obtain ⟨R, hR, rfl⟩ := s.loc S hS
  obtain ⟨d, hRd⟩ := exists_blowupChartData_mem_spec h𝔍 hD hR
  have hle : L.restrictSubalgebra d.A ≤ S' := (restrictSubalgebra_mono L (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd)).trans hdom.1
  obtain ⟨t, ht, ht0, hB⟩ := d.mem_normalizedBlowup_and_restrict_le_iff.1 ⟨hS', hle⟩
  have hch := d.isChartDefinedOverForm_baseChangeBlowupChart t
  rw [← d.restrictSubalgebra_baseChangeBlowupChart t] at hB
  obtain ⟨q, hq, hSq⟩ := hB
  obtain ⟨P, hP, hPq⟩ := exists_comap_restrictSubalgebraHom_eq hch hq
  have hdn : L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (d.baseChangeBlowupChart t) P) = S' := by rw [restrictSubalgebra_localizationAt hch hP, hPq, hSq]
  have hQ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (d.baseChangeBlowupChart t) P ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.baseChangeBlowupChart t) := ⟨P, hP, rfl⟩
  have hQl := ((specLocalization_rankOneBase g).spec_iff.1 hQ).1
  obtain ⟨W, hW, hWQ⟩ := (specLocalization_rankOneBase g).val_ex hQl
  obtain ⟨hWl, hWn, -⟩ := (specLocalization_rankOneBase g).val hW
  have hCW : d.baseChangeBlowupChart t ≤ W := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hQ).trans hWQ.1
  have hNW : d.blowupChart t ≤ W := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalizedBlowupChart_le (specLocalization_rankOneBase g) ((d.chart_le_baseChangeBlowupChart t).trans hCW) hWn
    (by rintro _ ⟨f, hf, rfl⟩; exact hCW (d.div_mem_baseChangeBlowupChart t hf))
  obtain ⟨R', ⟨h1, h2⟩, -⟩ := (specLocalization_rankOneBase g).centre hWl hNW
  refine ⟨R', ((d.mem_normalizedBlowup_and_chart_le_iff hX).2 ⟨t, ht, ht0, h1⟩).1, ?_⟩
  have h3 := dominates_of_dominates_of_le hQ ((specLocalization_rankOneBase g).spec_iff.1 h1).1
    ((d.baseChangeBlowupChart_le_blowupChart t).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec h1)) hWl hWQ h2
  rw [← hdn]
  exact dominates_restrictSubalgebra L h3

end

theorem _root_.Desingularization.SemistableReduction.LevelIdeals.normalizedBlowupDominatesForm : NormalizedBlowupDominatesForm.{u} := by
  intro kk _ _ g K _ _ L X s J 𝔍 hX _ h𝔍 hD
  exact ⟨fun R' hR' => Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts.exists_mem_normalizedBlowup_model_dominated hX h𝔍 hD hR', fun S' hS' => Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts.exists_restrictSubalgebra_dominates_of_mem_model hX h𝔍 hD hS'⟩

end Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts
