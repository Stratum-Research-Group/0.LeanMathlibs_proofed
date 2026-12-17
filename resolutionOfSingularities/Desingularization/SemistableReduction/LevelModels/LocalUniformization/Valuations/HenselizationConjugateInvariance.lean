import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ConjugateInvariantValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.CompleteClosure
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem henselizationIsConjugateInvariant_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]
    (hw : IsAdmissibleBase k Ω w) (hHBasic : HenselizationIsImmediateField k Ω w) : HenselizationIsConjugateInvariant k Ω w := by
  intro F E hE
  exact ClosureInCompletion.isConjugateInvariantValuation_of_henselization_eq w E p ((hHBasic F).2.2.2 E hE).2.1

theorem conjugateInvariantHenselianIntegral_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsAdmissibleBase k Ω w) : ConjugateInvariantHenselianIntegral k Ω w := by
  intro F hG
  refine ⟨?_, fun L hFL hL => ClosureInCompletion.isConjugateInvariantValuation_of_le_of_isIntegral hG hFL hL⟩
  ext a
  exact ⟨fun h => ClosureInCompletion.mem_of_mem_henselization hG h, fun h => ClosureInCompletion.mem_henselization_of_mem h⟩

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
