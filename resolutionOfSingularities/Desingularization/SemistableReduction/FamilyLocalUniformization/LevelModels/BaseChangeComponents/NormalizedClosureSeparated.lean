import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.ValuationCenterOnSections
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart

variable {k : Type u} [Field k] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
  (φ : G.functionField →+* K)

theorem isSeparatedVariety_normalizedClosureOfImage [X₀.IsSeparated] [CompactSpace X₀] (hR : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG g.vE)
    (hch : ∀ (U : X₀.affineOpens) (hU : ψ (genericPoint G) ∈ (U : X₀.Opens)), (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU).FG ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.FractionFieldEq (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.normalizedClosureOfImage g ψ φ) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X₀.affineOpens => ((U : X₀.Opens) : Set X₀))
    (fun U => (U : X₀.Opens).isOpen) (fun x _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩)
  have hcov : ∀ x : X₀, ∃ U ∈ t, x ∈ (U : X₀.Opens) := fun x => by
    obtain ⟨U, hU⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
    obtain ⟨hUt, hx⟩ := Set.mem_iUnion.1 hU
    exact ⟨U, hUt, hx⟩
  refine ⟨⟨⋃ U ∈ (t : Set X₀.affineOpens), {A | ∃ hU : ψ (genericPoint G) ∈ (U : X₀.Opens), A = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureChart.chart g ψ φ U hU)},
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Set.Finite.biUnion t.finite_toSet fun U _ => Set.Subsingleton.finite ?_
    rintro A ⟨_, rfl⟩ B ⟨_, rfl⟩
    rfl
  · obtain ⟨U, hUt, hx⟩ := hcov (ψ (genericPoint G))
    exact ⟨_, Set.mem_biUnion (Finset.mem_coe.2 hUt) ⟨hx, rfl⟩⟩
  · intro A hA
    obtain ⟨U, -, hU, rfl⟩ := Set.mem_iUnion₂.1 hA
    obtain ⟨hfg, hfr⟩ := hch U hU
    refine ⟨hR K _ hfg hfr, fun x => ?_, fun x hx => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isIntegral_of_isIntegral_normalization hx)⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
    exact ⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.le_normalization _ ha, b, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.le_normalization _ hb, hb0, rfl⟩
  · ext R
    constructor
    · rintro ⟨U, hU, hRU⟩
      obtain ⟨U', hU't, hc⟩ := hcov (U.2.fromSpec (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.centerOnSections g ψ φ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRU).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.chart_le_of_mem_spec_normalization g ψ φ hRU)))
      obtain ⟨hU', hR'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.exists_mem_spec_normalization_chart_of_center_mem g ψ φ U.2 U'.2 hRU hc
      exact Set.mem_iUnion₂.2 ⟨_, Set.mem_biUnion (Finset.mem_coe.2 hU't) ⟨hU', rfl⟩, hR'⟩
    · intro hRm
      obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRm
      obtain ⟨U, -, hU, rfl⟩ := Set.mem_iUnion₂.1 hA
      exact ⟨U, hU, hRA⟩
  · rintro R ⟨U, hU, hRU⟩ R' ⟨U', hU', hRU'⟩ 𝒪 h𝒪 hd hd'
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.eq_of_mem_spec_normalization_of_dominates g ψ φ U.2 U'.2 h𝒪 hRU hRU' hd hd'

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem normalizedClosureIsVariety_of_chartsFGWithFractionField (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ChartsFGWithFractionField.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedClosureIsVariety.{u} := by
  intro p _ k _ _ _ O _ _ _ _ g ι hft hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn i
  have hsep : X₀.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  have hcomp : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.isSeparatedVariety_normalizedClosureOfImage g _ _ hR (h1 p k O g ι hft hg hR X₀ f h K G Mg γ hF hiso hs hn i)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
