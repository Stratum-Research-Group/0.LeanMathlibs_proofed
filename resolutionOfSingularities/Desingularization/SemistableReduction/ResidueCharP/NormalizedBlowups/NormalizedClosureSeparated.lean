import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.CenterOfValuation
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
open Desingularization.SemistableReduction.LevelIdeals Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart Desingularization.SemistableReduction.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.LevelSubrings.NormalizedClosureChart (sectionToField)

variable {k : Type u} [Field k] (g : RankOneBase k) {G X₀ : Scheme.{u}} [IsIntegral G] (ψ : G ⟶ X₀) {K : Type u} [Field K] [Algebra g.Eb K]
  (φ : G.functionField →+* K)

theorem isSeparatedVariety_normalizedClosure [X₀.IsSeparated] [CompactSpace X₀] (hR : VertexValuationFinitenessAt g.vE)
    (hch : ∀ (U : X₀.affineOpens) (hU : ψ (genericPoint G) ∈ (U : X₀.Opens)), (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U hU).FG ∧ HasFractionField (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U hU)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (normalizedClosure g ψ φ) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X₀.affineOpens => ((U : X₀.Opens) : Set X₀))
    (fun U => (U : X₀.Opens).isOpen) (fun x _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hxU⟩)
  have hcov : ∀ x : X₀, ∃ U ∈ t, x ∈ (U : X₀.Opens) := fun x => by
    obtain ⟨U, hU⟩ := Set.mem_iUnion.1 (ht (Set.mem_univ x))
    obtain ⟨hUt, hx⟩ := Set.mem_iUnion.1 hU
    exact ⟨U, hUt, hx⟩
  refine ⟨⟨⋃ U ∈ (t : Set X₀.affineOpens), {A | ∃ hU : ψ (genericPoint G) ∈ (U : X₀.Opens), A = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (Desingularization.SemistableReduction.LevelIdeals.NormalizedClosureChart.chart g ψ φ U hU)},
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Set.Finite.biUnion t.finite_toSet fun U _ => Set.Subsingleton.finite ?_
    rintro A ⟨_, rfl⟩ B ⟨_, rfl⟩; rfl
  · obtain ⟨U, hUt, hx⟩ := hcov (ψ (genericPoint G))
    exact ⟨_, Set.mem_biUnion (Finset.mem_coe.2 hUt) ⟨hx, rfl⟩⟩
  · intro A hA
    obtain ⟨U, -, hU, rfl⟩ := Set.mem_iUnion₂.1 hA
    obtain ⟨hfg, hfr⟩ := hch U hU
    refine ⟨hR K _ hfg hfr, fun x => ?_, fun x hx => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_normalization_iff.2 (isIntegral_of_isIntegral_normalization hx)⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfr x
    exact ⟨a, le_normalization _ ha, b, le_normalization _ hb, hb0, rfl⟩
  · ext R
    constructor
    · rintro ⟨U, hU, hRU⟩
      obtain ⟨U', hU't, hc⟩ := hcov (U.2.fromSpec (center g ψ φ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRU).1 (chart_le_of_mem_spec_normalization g ψ φ hRU)))
      obtain ⟨hU', hR'⟩ := mem_spec_normalization_chart_of_center_mem g ψ φ U.2 U'.2 hRU hc
      exact Set.mem_iUnion₂.2 ⟨_, Set.mem_biUnion (Finset.mem_coe.2 hU't) ⟨hU', rfl⟩, hR'⟩
    · intro hRm
      obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRm
      obtain ⟨U, -, hU, rfl⟩ := Set.mem_iUnion₂.1 hA
      exact ⟨U, hU, hRA⟩
  · rintro R ⟨U, hU, hRU⟩ R' ⟨U', hU', hRU'⟩ 𝒪 h𝒪 hd hd'
    exact eq_of_dominates_of_mem_spec_normalization_chart g ψ φ U.2 U'.2 h𝒪 hRU hRU' hd hd'

end Desingularization.SemistableReduction.NormalizedBlowups.ChartSections
