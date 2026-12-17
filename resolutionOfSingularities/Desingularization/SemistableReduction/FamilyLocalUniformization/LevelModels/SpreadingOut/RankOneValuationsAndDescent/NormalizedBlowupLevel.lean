import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeModelBlowupChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelSpacePoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ComapSubalgebraNormal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}
variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}

theorem exists_finite_blowupChartData_cover (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) :
    ∃ 𝒟 : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍), 𝒟.Finite ∧ ∀ R ∈ X, ∃ d ∈ 𝒟, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.A := by
  obtain ⟨𝒜, hfin, h𝒜, hcov⟩ := s.cov
  have hsub : ∀ A ∈ 𝒜, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X := fun A hA => by
    rw [hcov]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA
  have hex : ∀ A : 𝒜, ∃ d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍, d.A = A := fun A =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_blowupChartData_chart_eq h𝔍 hD (h𝒜 A A.2).1 (h𝒜 A A.2).2 (hsub A A.2)
  choose dd hdd using hex
  haveI : Finite 𝒜 := hfin.to_subtype
  refine ⟨Set.range dd, Set.finite_range dd, fun R hR => ?_⟩
  rw [hcov] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨dd ⟨A, hA⟩, ⟨_, rfl⟩, by rw [hdd]; exact hRA⟩

theorem formUniformizer_mem_of_mem_normalizedBlowup {S' : Subalgebra kk L.formField} (hS' : S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍) : L.formUniformizer ∈ S' := by
  obtain ⟨S, hS, j, hj, hj0, B0, hB0, hspec, hdom⟩ := hS'
  exact hdom.1 (s.pin S hS)

theorem exists_mem_spec_baseChangeModelBlowupChart (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍)
    {𝒟 : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍)} (h𝒟 : ∀ R ∈ X, ∃ d ∈ 𝒟, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec d.A)
    {R' : Subalgebra g.vE.integer K} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) :
    ∃ d ∈ 𝒟, ∃ t ∈ d.T, t ≠ 0 ∧ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.baseChangeModelBlowupChart t) := by
  obtain ⟨R, hR, j, hj, hj0, chart, hA0, hspec, hdom⟩ := id hR'
  obtain ⟨d, hd, hRd⟩ := h𝒟 R hR
  obtain ⟨t, ht, ht0, hN⟩ := (d.mem_normalizedBlowup_and_chart_le_iff hX).1 ⟨hR', (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd).trans hdom.1⟩
  exact ⟨d, hd, t, ht, ht0, by rw [d.baseChangeModelBlowupChart_eq_blowupChart hD hr ht ht0]; exact hN⟩

theorem spec_baseChangeModelBlowupChart_subset_normalizedBlowup (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍) (d : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.BlowupChartData s J 𝔍) {t : L.formField}
    (ht : t ∈ d.T) (ht0 : t ≠ 0) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (d.baseChangeModelBlowupChart t) ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J := fun R' hR' =>
  ((d.mem_normalizedBlowup_and_chart_le_iff hX).2 ⟨t, ht, ht0, by rw [← d.baseChangeModelBlowupChart_eq_blowupChart hD hr ht ht0]; exact hR'⟩).1

theorem comapSubalgebra_mem_normalizedBlowup (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍)
    {R' : Subalgebra g.vE.integer K} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) : L.comapSubalgebra R' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍 := by
  obtain ⟨𝒟, -, h𝒟⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_finite_blowupChartData_cover h𝔍 hD
  obtain ⟨d, -, t, ht, ht0, P, hP, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_spec_baseChangeModelBlowupChart hX hD hr h𝒟 hR'
  obtain ⟨-, hch, hmod⟩ := d.baseChangeModelBlowupChart_fg_isChartDefinedOver t
  exact (d.mem_normalizedBlowup_and_modelChart_le_iff.2 ⟨t, ht, ht0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.comapSubalgebra_localizationAt_mem_spec hch hmod hP⟩).1

theorem isPointDefinedOver_of_mem_normalizedBlowup (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍)
    {R' : Subalgebra g.vE.integer K} (hR' : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R') : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R' := by
  obtain ⟨𝒟, -, h𝒟⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_finite_blowupChartData_cover h𝔍 hD
  obtain ⟨d, -, t, ht, ht0, P, hP, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_spec_baseChangeModelBlowupChart hX hD hr h𝒟 hR'
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.seriesIsOfLevel_refinement kk g K L (d.baseChangeModelBlowupChart t) P hP (d.baseChangeModelBlowupChart_fg_isChartDefinedOver t).2.1 hV).1

theorem spaceIsOfLevel_normalizedBlowup (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍) :
    Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) := by
  obtain ⟨𝒟, hfin, h𝒟⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_finite_blowupChartData_cover h𝔍 hD
  refine ⟨⋃ d ∈ 𝒟, (fun t => d.baseChangeModelBlowupChart t) '' {t | t ∈ d.T ∧ t ≠ 0},
    hfin.biUnion fun d _ => (d.fin.subset (t := {t | t ∈ d.T ∧ t ≠ 0}) (by intro t ht; exact ht.1)).image _, ?_, ?_⟩
  · intro A hA
    obtain ⟨d, -, t, ⟨ht, ht0⟩, rfl⟩ := Set.mem_iUnion₂.1 hA
    exact ⟨d.isAffineChart_baseChangeModelBlowupChart hD hr ht ht0, (d.baseChangeModelBlowupChart_fg_isChartDefinedOver t).2.1⟩
  · ext R'
    constructor
    · intro hR'
      obtain ⟨d, hd, t, ht, ht0, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_spec_baseChangeModelBlowupChart hX hD hr h𝒟 hR'
      exact Set.mem_iUnion₂.2 ⟨d.baseChangeModelBlowupChart t, Set.mem_iUnion₂.2 ⟨d, hd, t, ⟨ht, ht0⟩, rfl⟩, h⟩
    · intro hR'
      obtain ⟨A, hA, h⟩ := Set.mem_iUnion₂.1 hR'
      obtain ⟨d, -, t, ⟨ht, ht0⟩, rfl⟩ := Set.mem_iUnion₂.1 hA
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.spec_baseChangeModelBlowupChart_subset_normalizedBlowup hX hD hr d ht ht0 h

theorem exists_eq_comapSubalgebra_of_subfieldIntegers_subset (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍)
    {S' : Subalgebra kk L.formField} (hS' : S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍) (hO : L.subfieldIntegers ⊆ (S' : Set L.formField)) :
    ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, S' = L.comapSubalgebra R' := by
  obtain ⟨R, hR, hdom⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_mem_dominates_comapSubalgebra_of_subfieldIntegers_subset h𝔍 hD hS' hO
  obtain ⟨d, hRd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_blowupChartData_mem_spec h𝔍 hD hR
  have hle : d.A' ≤ S' := (d.modelChart_le_comapSubalgebra_chart.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mono L (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_of_mem_spec hRd))).trans hdom.1
  obtain ⟨t, ht, ht0, hB⟩ := d.mem_normalizedBlowup_and_modelChart_le_iff.1 ⟨hS', hle⟩
  obtain ⟨-, hch, hmod⟩ := d.baseChangeModelBlowupChart_fg_isChartDefinedOver t
  obtain ⟨q, hq, hSq⟩ := hmod.mem_spec_of_subfieldIntegers_subset hB hO
  obtain ⟨P, hP, hPq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq L hch hq
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (d.baseChangeModelBlowupChart t) P, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.spec_baseChangeModelBlowupChart_subset_normalizedBlowup hX hD hr d ht ht0 ⟨P, hP, rfl⟩, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hP, hPq, hSq]⟩

theorem exists_isVertical_eq_comapSubalgebra (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍)
    {S' : Subalgebra kk L.formField} (hS' : S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍) (hv : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S') :
    ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' ∧ S' = L.comapSubalgebra R' := by
  have hO : L.subfieldIntegers ⊆ (S' : Set L.formField) := by
    obtain ⟨S, hS, j, hj, hj0, B0, hB0, hspec, hdom⟩ := id hS'
    have hvS : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S := ⟨s.pin S hS, fun hU => hv.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelIdeal.isUnitIn_mono hdom.1 hU)⟩
    obtain ⟨R, -, -, rfl⟩ := s.vert S hS hvS
    exact fun y hy => hdom.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfieldIntegers_subset_comapSubalgebra_of_subalgebra L R hy)
  obtain ⟨R', hR', e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_eq_comapSubalgebra_of_subfieldIntegers_subset hX h𝔍 hD hr hS' hO
  exact ⟨R', hR', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_of_formUniformizer_mem_nonUnits L (by rw [← e]; exact hv), e⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
