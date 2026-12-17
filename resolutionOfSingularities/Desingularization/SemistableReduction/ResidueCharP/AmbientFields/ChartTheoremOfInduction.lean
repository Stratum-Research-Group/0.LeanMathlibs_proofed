import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.GaussExtensionCoordinateShifts
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.LocalUniformizationReduction
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.EquivFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem completeSpace_of_isCompleteV (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] (h : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.IsCompleteValuation (normValuation Ω)) : CompleteSpace Ω := by
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  obtain ⟨b, hb⟩ := h a (fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha (ε : ℝ) (NNReal.coe_pos.2 hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hN m hm n hn
    rw [dist_eq_norm] at h1
    have h2 : ((‖a m - a n‖₊ : ℝ≥0) : ℝ) < ε := by simpa using h1
    exact NNReal.coe_lt_coe.1 h2)
  refine ⟨b, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hb ⟨ε, hε.le⟩ hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 : ‖a n - b‖₊ < (⟨ε, hε.le⟩ : ℝ≥0) := hN n hn
  rw [dist_eq_norm]
  exact NNReal.coe_lt_coe.2 h1

theorem chartTheoremFromInduction_of_charP {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] (p : ℕ) [Fact p.Prime]
    [CharP kk p] : ChartTheoremFromInduction kk g Ω p := by
  intro hO hB hInd hAF hFE hFlowExtendsToGaussExtension hDiv hTE hLC K₀ j T hE hAI hMonomialLocalUniformization hFull
  have : IsAlgClosed Ω := hO.algc
  have : CompleteSpace Ω := completeSpace_of_isCompleteV Ω hO.cpl
  intro N a hN hGa n FF hGrp hTor m Ax γ hγ A hA Ψ hΨ
  obtain ⟨s, u, c, ℓ, C, FF', Tor, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.exists_gaussExtension_valuationChart_of_coordinateShifts p (normValuation_natCast_lt_one g Ω hO p) hB hInd hAF hFE hFlowExtendsToGaussExtension hDiv hTE hLC K₀ j T hE hAI hMonomialLocalUniformization hFull N a hN hGa n
      (fun t => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.toEquivFamily (FF t)) hGrp hTor m Ax γ hγ A hA Ψ hΨ
  exact ⟨s, u, c, ℓ, C, fun t => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.ofEquivFamily (FF' t), fun i => Desingularization.SemistableReduction.LevelSubrings.DefinitionEquivalences.ofEquivFamily (Tor i), h1, h2, h3, h4, h5, h6, h7, h8⟩

end Desingularization.SemistableReduction.LevelIdeals
