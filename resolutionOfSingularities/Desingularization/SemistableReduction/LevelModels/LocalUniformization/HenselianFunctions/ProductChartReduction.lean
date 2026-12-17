import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsProductChartSamePi : Prop := ∀ (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) (N : ℕ) (a : Fin N → Ω), IsGaussTuple (normValuation Ω) K.val a 1 →
  ∃ C' : ValuationChart (normValuation Ω) (adjoinParams K a), C'.R = productChartRing C a ∧ C'.HasParameters C.x C.y ∧ C'.HasPiAndComplementaryParameter C.π C.x0 ∧ ∃ e : Fin C'.s ≃ Fin C.s ⊕ Fin N,
    ∀ l, C'.W l = Sum.elim C.W a (e l)

variable {k Ω}
theorem existsProductChart_of_existsProductChartSamePi (h : ExistsProductChartSamePi k Ω) : ExistsProductChart k Ω := fun K C N a ha => by
  obtain ⟨C', h1, h2, _, h3⟩ := h K C N a ha
  exact ⟨C', h1, h2, h3⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
