import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificChartLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem goodOfTorificBlowup_of_charts (hB : SpecLocalizationProperties vk) (hMG : UnramifiedOverMonoidAlgebraIsGoodChart vk) (hGL : InvariantChartComapIsChart vk) (hTC : TorificMonoidFiniteAndSplitWithConstants vk) (hExistsHomogeneousLogCoords : ExistsHomogeneousLogCoordinates vk)
    (hTCh : ExistsInvariantUnramifiedChart vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (hTH : GoodOfHorizontalPoint vk) : GoodOfTorificBlowup vk := by
  intro K K' _ _ _ _ i μ E M c g hT R' hR' hG R'' hR''
  have hER : E ≤ R' := le_of_mem_spec hR'
  have hgR : i g ∈ R' := hER hT.g_mem
  have hbd : ∃ ϖ' : k, ϖ' ≠ 0 ∧ vk ϖ' < 1 ∧ GlobalPrincipalization.radical R' {i g} = GlobalPrincipalization.radical R' {algebraMap k K' ϖ'} := by
    obtain ⟨C⟩ := hG
    obtain ⟨ϖ', h0, h1, e⟩ := C.bdry
    refine ⟨ϖ', h0, h1, ?_⟩
    rw [← e]
    show _ = GlobalPrincipalization.radical R' (span R' {i g})
    rw [radical_span]
  by_cases hv : ∃ a : k, a ≠ 0 ∧ vk a < 1 ∧ algebraMap k K' a ∈ nonunitsIn R'
  · obtain ⟨D⟩ := hExistsHomogeneousLogCoords i μ E M c g hT R' hR' hG hv
    obtain ⟨A₀, χ₀, hχ₀, hA₀, hsp₀, hU₀, hR'B⟩ := hTCh i μ E M c g hT R' hR' D
    obtain ⟨gl, hglp, hconst, hch, hR''A, hRR, hgood⟩ :=
      exists_torificChartMonoid_chart_of_mem_normalizedBlowup hB hM1 hMG hTC hT.pos hT.top hgR hv hbd D A₀ χ₀ hχ₀ hA₀ hsp₀ hU₀ hR'B hR''
    exact ⟨hgood, hasLogCoordinates_comap_of_mem_spec_torificChart hM1 hMG hGL hTC hT.pos hT.tr hT.top hgR hT.g_ne hbd D A₀ χ₀ hχ₀ hA₀ hU₀ gl hglp hconst hch hR''A hRR⟩
  · obtain ⟨ϖ', h0, h1, e⟩ := hbd
    have hϖR : algebraMap k K' ϖ' ∈ R' := R'.algebraMap_mem (⟨ϖ', h1.le⟩ : vk.integer)
    have hϖU : IsUnitIn R' (algebraMap k K' ϖ') := by
      by_contra hn
      exact hv ⟨ϖ', h0, h1, hϖR, hn⟩
    have hgU : IsUnitIn R' (i g) := isUnitIn_of_mem_radical hϖU (by rw [e]; exact mem_radical_singleton_self hϖR) hgR
    have hμU : IsUnitIn R' μ := isUnitIn_of_mem_radical hgU (radical_mono hER hT.mu.2) (hER hT.mu.1)
    obtain rfl : R'' = R' := eq_of_mem_normalizedBlowup_of_isUnitIn hB hT.chart hR' hμU hR''
    exact ⟨hG, hTH i μ E M c g hT _ hR' hG hv⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
