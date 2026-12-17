import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizedBlowupLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ModelChartOverCurve
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadingData
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizingCurve
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K}

theorem exists_affineChart_subset_of_comapSubalgebra_mem {𝒴 : Desingularization.LogRegularModels.Model kk L.formField} (h𝒴 : Desingularization.LogRegularModels.IsNormalVariety 𝒴) {A : Subalgebra g.vE.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hAL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (hsub : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, L.comapSubalgebra R ∈ 𝒴) :
    ∃ A' : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsAffineChart A' ∧ Desingularization.LogRegularModels.spec A' ⊆ 𝒴 ∧ Desingularization.SemistableReduction.LevelSubrings.IsLocalizationAtUnits L (L.comapSubalgebra A) A' := by
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk
  obtain ⟨c⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.nonempty_pointedAffineCurve Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsFGSubalgebraLocalizingToLevelRing L
  obtain ⟨A₁, hc1, hO1, hm1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsModelChartOverCurve kk g K L c A hA hAL
  set Γ : Set L.formField := {f | f ∈ A₁ ∧ f ≠ 0 ∧ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₁ f) ⊆ 𝒴} with hΓ
  set 𝔟 : Ideal A₁ := Ideal.span {x : A₁ | (x : L.formField) ∈ Γ} with h𝔟
  have hnd : ¬ Disjoint (𝔟 : Set A₁) (c.unitsSubmonoid A₁ : Set A₁) := by
    intro hdis
    obtain ⟨P, hP, hle, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
    have hSs : Desingularization.LogRegularModels.localizationAt A₁ P ∈ Desingularization.LogRegularModels.spec A₁ := ⟨P, hP, rfl⟩
    have hOS := c.subfieldIntegers_subset_localizationAt_of_disjoint hO1 hPd
    obtain ⟨q, hq, hSq⟩ := hm1.mem_spec_of_subfieldIntegers_subset hSs hOS
    obtain ⟨p, hp, hpq⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isPrime_comap_eq L hAL hq
    have hdn : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.LogRegularModels.localizationAt A₁ P := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hAL hp, hpq, hSq]
    have hin := hsub _ ⟨p, hp, rfl⟩
    rw [hdn] at hin
    obtain ⟨B, hB, hSB, hBY⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).pt h𝒴 hin
    obtain ⟨f, hf, g', hg, hUf, hUg, he⟩ := hB0.refine hc1 hB hSs hSB
    have hfΓ : f ∈ Γ := ⟨hf, hUf.2.1, by
      rw [he, (hB0.away_chart hB hg hUg.2.1).2]
      exact fun R hR => hBY hR.1⟩
    have hfP : (⟨f, hf⟩ : A₁) ∈ P := hle (Ideal.subset_span hfΓ)
    have h1 : (1 : A₁) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
    have hn := Desingularization.SemistableReduction.LevelSubrings.mem_nonUnits_localizationAt_of_mul_eq hP (x := f) (Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem _ hf) (a := ⟨f, hf⟩) (b := 1) h1 hfP (by simp)
    exact hn.2 hUf
  obtain ⟨t, ht𝔟, htU⟩ := Set.not_disjoint_iff.1 hnd
  have hac := hB0.away_chart hc1 t.2 htU.2.1
  refine ⟨Desingularization.SemistableReduction.BirationalAlgebra.away A₁ t, hac.1, fun R hR => ?_, hm1.away htU.2.2⟩
  rw [hac.2] at hR
  have hRl := (hB0.spec_iff.1 hR.1).1
  have hts := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spanIn_of_mem_span (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR.1) _ ht𝔟
  have hex : ∃ f ∈ Γ, Desingularization.LogRegularModels.IsUnitIn R f := by
    by_contra hno
    push Not at hno
    have hsub : Γ ⊆ Desingularization.LogRegularModels.nonUnits R := fun f hf => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR.1 hf.1, hno f hf⟩
    have h2 : (t : L.formField) ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R) := Submodule.span_mono hsub hts
    rw [hB0.nonU_add hRl] at h2
    exact h2.2 hR.2
  obtain ⟨f, hf, hUf⟩ := hex
  refine hf.2.2 ?_
  rw [(hB0.away_chart hc1 hf.1 hf.2.1).2]
  exact ⟨hR.1, hUf⟩

variable {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L X} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField}

noncomputable def spreadNormalizedBlowup (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X) (h𝔍 : Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍) (hD : Desingularization.SemistableReduction.LevelSubrings.IsIdealForm s J 𝔍) (hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.IsRadicalUniformizerSpan s 𝔍) :
    Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) where
  𝒳 := Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍
  var := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isNormalVariety_normalizedBlowup h𝔍
  pin := fun _ hS' => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.formUniformizer_mem_of_mem_normalizedBlowup hS'
  sub := fun _ hR' => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mem_normalizedBlowup hX h𝔍 hD hr hR'
  lev := fun _ hR' hV => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isPointDefinedOver_of_mem_normalizedBlowup hX h𝔍 hD hr hR' hV
  cov := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.spaceIsOfLevel_normalizedBlowup hX h𝔍 hD hr
  vert := fun _ hS' hv => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_isVertical_eq_comapSubalgebra hX h𝔍 hD hr hS' hv
  loc := fun _ hS' hO => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_eq_comapSubalgebra_of_subfieldIntegers_subset hX h𝔍 hD hr hS' hO
  chart := fun _ hA hAX hAL => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.exists_affineChart_subset_of_comapSubalgebra_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.isNormalVariety_normalizedBlowup h𝔍) hA hAL fun _ hR => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.comapSubalgebra_mem_normalizedBlowup hX h𝔍 hD hr (hAX hR)

end

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_spreadsOut_of_reducedFiber : Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupSpreadsOutOfReducedFiber.{u} := by
  intro kk _ _ g K _ _ L X s J 𝔍 hX _ h𝔍 hD hr
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.spreadNormalizedBlowup hX h𝔍 hD hr, rfl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts
