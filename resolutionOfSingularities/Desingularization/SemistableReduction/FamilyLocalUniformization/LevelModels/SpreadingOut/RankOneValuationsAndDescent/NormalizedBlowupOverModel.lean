import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BlowupChartData
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LevelIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationVarietyAxioms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraNormal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationPoint
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem dominates_of_le_of_dominates {C Q R' W : Subalgebra g.vE.integer K} (hQ : Q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec C) (hR' : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R')
    (hC : C ≤ R') (hW : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra W) (h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W Q) (h2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates W R') :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' Q := by
  obtain ⟨Q1, ⟨hQ1, hd1⟩, -⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).centre hR' hC
  have hu := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).centre hW (hC.trans h2.1)
  have e : Q1 = Q := hu.unique ⟨hQ1, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.dominates_trans hd1 h2⟩ ⟨hQ, h1⟩
  rw [← e]
  exact hd1
end

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}

theorem isNormalVariety_normalizedBlowup (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍) :=
  ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).var s.var h𝔍).1

theorem isLocalSubalgebra_of_mem_normalizedBlowup (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) {S' : Subalgebra kk L.formField} (hS' : S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S' := by
  obtain ⟨A, hA, h1, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isNormalVariety_normalizedBlowup h𝔍) hS'
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).spec_iff.1 h1).1

theorem mem_normalizedBlowup_of_isUnitIn_formUniformizer (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) {S : Subalgebra kk L.formField} (hS : S ∈ s.𝒳)
    (hU : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer) :
    S ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍 ∧ ∀ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, Desingularization.LogRegularModels.Dominates S' S → S' = S := by
  have h1 : (1 : L.formField) ∈ 𝔍 S := hD.2 S hS hU
  obtain ⟨A, hA, hSA, hAX⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt s.var hS
  obtain ⟨T, -, hTA, -, hgen⟩ := h𝔍 A hA hAX
  have hTS : T ⊆ (S : Set L.formField) := fun x hx => Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hSA (hTA hx)
  have hp : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt 𝔍 S := ⟨1, by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_one, hgen S hSA]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.spanIn_eq_of_isUnitIn_mem hTS (u := 1) ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
      (by rw [← hgen S hSA]; exact h1)⟩
  have hSY : S ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍 := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk).of_princ s.var h𝔍 hS).2 hp
  exact ⟨hSY, fun S' hS' hd =>
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).dom_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isNormalVariety_normalizedBlowup h𝔍) hS' hSY (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isLocalSubalgebra_of_mem_normalizedBlowup h𝔍 hS') (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.dominates_refl S') hd⟩

theorem exists_mem_dominates_comapSubalgebra_of_subfieldIntegers_subset (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) {S' : Subalgebra kk L.formField}
    (hS' : S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍) (hO : L.subfieldIntegers ⊆ (S' : Set L.formField)) :
    ∃ R ∈ X, Desingularization.LogRegularModels.Dominates S' (L.comapSubalgebra R) := by
  obtain ⟨S, hS, j, hj, hj0, B0, hB0, hspec, hdom⟩ := id hS'
  by_cases hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · obtain ⟨R, hR, -, rfl⟩ := s.vert S hS hv
    exact ⟨R, hR, hdom⟩
  · have hU : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer := by
      by_contra h
      exact hv ⟨s.pin S hS, h⟩
    have e := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.mem_normalizedBlowup_of_isUnitIn_formUniformizer h𝔍 hD hS hU).2 S' hS' hdom
    subst e
    obtain ⟨R, hR, e⟩ := s.loc S' hS hO
    exact ⟨R, hR, by rw [← e]; exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.dominates_refl _⟩

theorem exists_mem_normalizedBlowup_dominated_of_mem (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍)
    {R' : Subalgebra g.vE.integer K} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) :
    ∃ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R') S' := by
  obtain ⟨R, hR, j, hj, hj0, chart, hA0, hspec, hdom⟩ := id hR'
  obtain ⟨d, hRd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_blowupChartData_mem_spec h𝔍 hD hR
  obtain ⟨t, ht, ht0, hN⟩ := (d.mem_normalizedBlowup_and_chart_le_iff hX).1 ⟨hR', (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd).trans hdom.1⟩
  have hloc := ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).spec_iff.1 hN).1
  have hle : d.modelBlowupChart t ≤ L.comapSubalgebra R' := fun b hb =>
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hN (d.baseChangeModelBlowupChart_le_blowupChart t (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.embedding_mem_baseChangeSubalgebra L hb))
  obtain ⟨S', ⟨h1, h2⟩, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk).centre (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isLocalSubalgebra_comapSubalgebra L hloc) hle
  exact ⟨S', (d.mem_normalizedBlowup_and_modelChart_le_iff.2 ⟨t, ht, ht0, h1⟩).1, h2⟩

theorem exists_comapSubalgebra_dominates_of_subfieldIntegers_subset (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍)
    {S' : Subalgebra kk L.formField} (hS' : S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍) (hO : L.subfieldIntegers ⊆ (S' : Set L.formField)) :
    ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R') S' := by
  obtain ⟨R, hR, hdom⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_dominates_comapSubalgebra_of_subfieldIntegers_subset h𝔍 hD hS' hO
  obtain ⟨d, hRd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_blowupChartData_mem_spec h𝔍 hD hR
  have hle : d.A' ≤ S' := (d.modelChart_le_comapSubalgebra_chart.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono L (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd))).trans hdom.1
  obtain ⟨t, ht, ht0, hB⟩ := d.mem_normalizedBlowup_and_modelChart_le_iff.1 ⟨hS', hle⟩
  obtain ⟨-, hch, hmod⟩ := d.baseChangeModelBlowupChart_fg_isChartDefinedOver t
  obtain ⟨q, hq, hSq⟩ := hmod.mem_spec_of_subfieldIntegers_subset hB hO
  obtain ⟨P, hP, hPq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq L hch hq
  have hdn : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (d.baseChangeModelBlowupChart t) P) = S' := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hP, hPq, hSq]
  have hQ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (d.baseChangeModelBlowupChart t) P ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.baseChangeModelBlowupChart t) := ⟨P, hP, rfl⟩
  have hQl := ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).spec_iff.1 hQ).1
  obtain ⟨W, hW, hWQ⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).val_ex hQl
  obtain ⟨hWl, hWn, -⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).val hW
  have hCW : d.baseChangeModelBlowupChart t ≤ W := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hQ).trans hWQ.1
  have hNW : d.blowupChart t ≤ W := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalizedBlowupChart_le (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g) ((d.chart_le_baseChangeModelBlowupChart t).trans hCW) hWn
    (by rintro _ ⟨f, hf, rfl⟩; exact hCW (d.div_mem_baseChangeModelBlowupChart t hf))
  obtain ⟨R', ⟨h1, h2⟩, -⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).centre hWl hNW
  refine ⟨R', ((d.mem_normalizedBlowup_and_chart_le_iff hX).2 ⟨t, ht, ht0, h1⟩).1, ?_⟩
  have h3 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.dominates_of_le_of_dominates hQ ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g).spec_iff.1 h1).1
    ((d.baseChangeModelBlowupChart_le_blowupChart t).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec h1)) hWl hWQ h2
  rw [← hdn]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.dominates_comapSubalgebra L h3

end

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowupLiesOverLevelModel : Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupLiesOverLevelModel.{u} := by
  intro kk _ _ g K _ _ L X s J 𝔍 hX _ h𝔍 hD
  exact ⟨fun R' hR' => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_normalizedBlowup_dominated_of_mem hX h𝔍 hD hR', fun S' hS' hO => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_comapSubalgebra_dominates_of_subfieldIntegers_subset hX h𝔍 hD hS' hO⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
