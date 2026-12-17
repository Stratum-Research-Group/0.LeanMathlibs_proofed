import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NormalizedBlowupCover
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.BaseChangeBlowupChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Mathlib
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts
open Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : FormModel L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

theorem exists_finite_blowupChartData_cover (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) :
    ∃ 𝒟 : Set (BlowupChartData s J 𝔍), 𝒟.Finite ∧ ∀ R ∈ X, ∃ d ∈ 𝒟, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.A := by
  obtain ⟨𝒜, hfin, h𝒜, hcov⟩ := s.cov
  have hsub : ∀ A ∈ 𝒜, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := fun A hA => by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  have hex : ∀ A : 𝒜, ∃ d : BlowupChartData s J 𝔍, d.A = A := fun A =>
    exists_blowupChartData_chart_eq h𝔍 hD (h𝒜 A A.2).1 (h𝒜 A A.2).2 (hsub A A.2)
  choose dd hdd using hex
  haveI : Finite 𝒜 := hfin.to_subtype
  refine ⟨Set.range dd, Set.finite_range dd, fun R hR => ?_⟩
  rw [hcov] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨dd ⟨A, hA⟩, ⟨_, rfl⟩, by rw [hdd]; exact hRA⟩

theorem exists_mem_spec_baseChangeBlowupChart_of_mem_normalizedBlowup (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍)
    {𝒟 : Set (BlowupChartData s J 𝔍)} (h𝒟 : ∀ R ∈ X, ∃ d ∈ 𝒟, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.A)
    {R' : Subalgebra g.vE.integer K} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) :
    ∃ d ∈ 𝒟, ∃ t ∈ d.T, t ≠ 0 ∧ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.baseChangeBlowupChart t) := by
  obtain ⟨R, hR, j, hj, hj0, affineChart, hA0, hspec, hdom⟩ := id hR'
  obtain ⟨d, hd, hRd⟩ := h𝒟 R hR
  obtain ⟨t, ht, ht0, hN⟩ := (d.mem_normalizedBlowup_and_chart_le_iff hX).1 ⟨hR', (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd).trans hdom.1⟩
  exact ⟨d, hd, t, ht, ht0, by rw [Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.baseChangeBlowupChart_eq_blowupChart d hRF hD hr ht ht0]; exact hN⟩

theorem spec_baseChangeBlowupChart_subset_normalizedBlowup (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) (d : BlowupChartData s J 𝔍) {t : L.FormField}
    (ht : t ∈ d.T) (ht0 : t ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.baseChangeBlowupChart t) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J := fun R' hR' =>
  ((d.mem_normalizedBlowup_and_chart_le_iff hX).2 ⟨t, ht, ht0, by rw [← Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.baseChangeBlowupChart_eq_blowupChart d hRF hD hr ht ht0]; exact hR'⟩).1

theorem restrictSubalgebra_mem_normalizedBlowup (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍)
    {R' : Subalgebra g.vE.integer K} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) : L.restrictSubalgebra R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍 := by
  obtain ⟨𝒟, -, h𝒟⟩ := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.exists_finite_blowupChartData_cover h𝔍 hD
  obtain ⟨d, -, t, ht, ht0, P, hP, rfl⟩ := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.exists_mem_spec_baseChangeBlowupChart_of_mem_normalizedBlowup hRF hX hD hr h𝒟 hR'
  have h := restrictSubalgebra_localizationAt_mem_spec (d.isChartDefinedOverForm_baseChangeBlowupChart t) hP
  rw [d.restrictSubalgebra_baseChangeBlowupChart t] at h
  exact (d.mem_normalizedBlowup_and_restrict_le_iff.2 ⟨t, ht, ht0, h⟩).1

theorem isCoveredByFormCharts_normalizedBlowup (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍) :
    IsCoveredByFormCharts L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) := by
  obtain ⟨𝒟, hfin, h𝒟⟩ := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.exists_finite_blowupChartData_cover h𝔍 hD
  refine ⟨⋃ d ∈ 𝒟, (fun t => d.baseChangeBlowupChart t) '' {t | t ∈ d.T ∧ t ≠ 0},
    hfin.biUnion fun d _ => (d.fin.subset (by intro t ht; exact ht.1)).image _, ?_, ?_⟩
  · intro A hA
    obtain ⟨d, -, t, ⟨ht, ht0⟩, rfl⟩ := Set.mem_iUnion₂.1 hA
    exact ⟨Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.BaseChangeBlowupChart.isAffineChart_baseChangeBlowupChart d hRF hD hr ht ht0, d.isChartDefinedOverForm_baseChangeBlowupChart t⟩
  · ext R'
    constructor
    · intro hR'
      obtain ⟨d, hd, t, ht, ht0, h⟩ := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.exists_mem_spec_baseChangeBlowupChart_of_mem_normalizedBlowup hRF hX hD hr h𝒟 hR'
      exact Set.mem_iUnion₂.2 ⟨d.baseChangeBlowupChart t, Set.mem_iUnion₂.2 ⟨d, hd, t, ⟨ht, ht0⟩, rfl⟩, h⟩
    · intro hR'
      obtain ⟨A, hA, h⟩ := Set.mem_iUnion₂.1 hR'
      obtain ⟨d, -, t, ⟨ht, ht0⟩, rfl⟩ := Set.mem_iUnion₂.1 hA
      exact Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.spec_baseChangeBlowupChart_subset_normalizedBlowup hRF hX hD hr d ht ht0 h

theorem exists_restrictSubalgebra_eq_of_mem_normalizedBlowup (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE) (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf s.𝒳 𝔍) (hD : IsIdealForm s J 𝔍) (hr : PiSpanIsRadical s 𝔍)
    {S' : Subalgebra L.valuation.integer L.FormField} (hS' : S' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup s.𝒳 𝔍) :
    ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, S' = L.restrictSubalgebra R' := by
  obtain ⟨S, hS, j, hj, hj0, B0, hB0, hspec, hdom⟩ := id hS'
  obtain ⟨R, hR, rfl⟩ := s.loc S hS
  obtain ⟨d, hRd⟩ := exists_blowupChartData_mem_spec h𝔍 hD hR
  have hle : L.restrictSubalgebra d.A ≤ S' := (restrictSubalgebra_mono L (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd)).trans hdom.1
  obtain ⟨t, ht, ht0, hB⟩ := d.mem_normalizedBlowup_and_restrict_le_iff.1 ⟨hS', hle⟩
  have hch := d.isChartDefinedOverForm_baseChangeBlowupChart t
  rw [← d.restrictSubalgebra_baseChangeBlowupChart t] at hB
  obtain ⟨q, hq, hSq⟩ := hB
  obtain ⟨P, hP, hPq⟩ := exists_comap_restrictSubalgebraHom_eq hch hq
  exact ⟨_, Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts.spec_baseChangeBlowupChart_subset_normalizedBlowup hRF hX hD hr d ht ht0 ⟨P, hP, rfl⟩, by rw [Desingularization.SemistableReduction.LevelIdeals.NormalizedBlowupCharts.restrictSubalgebra_localizationAt hch hP, hPq, hSq]⟩

end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedBlowupCharts
