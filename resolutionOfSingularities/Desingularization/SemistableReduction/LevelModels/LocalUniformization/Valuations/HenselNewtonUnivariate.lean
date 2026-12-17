import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselRoot
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.KrasnerLemma

theorem henselNewtonUnivariate_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsAdmissibleBase k Ω w)
    (hHBasic : HenselizationIsImmediateField k Ω w) (hNP : NewtonPolygonRootCount Ω w) (hHIso : HenselizationIsConjugateInvariant k Ω w) : HenselNewtonUnivariate k Ω w :=
  ⟨fun F G θ₀ hG hθ₀ hw0 hlt => exists_root_mem_henselization_of_lt_sq hHBasic hNP hHIso F G θ₀ hG hθ₀ hw0 hlt,
    fun G θ θ' hG hθ h0 h0' hlt => eq_of_eval_eq_zero_of_valuation_sub_lt G θ θ' hG hθ h0 h0' hlt⟩

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
