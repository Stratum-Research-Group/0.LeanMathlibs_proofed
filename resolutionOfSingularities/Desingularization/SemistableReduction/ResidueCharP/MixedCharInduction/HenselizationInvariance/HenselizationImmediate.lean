import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationConjugateInvariance
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
open IntermediateField
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations hiding ClosureInCompletion.isConjugateInvariantValuation_of_henselization_eq henselizationIsConjugateInvariant_of_isAdmissibleBase
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
theorem henselizationIsConjugateInvariant_of_isImmediateField {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime]
    (hw : IsAdmissibleBase k Ω w) (hHBasic : HenselizationIsImmediateField k Ω w) : HenselizationIsConjugateInvariant k Ω w := by
  intro F E hE
  exact ConjugateInvariance.isConjugateInvariantValuation_of_henselization_eq w E p ((hHBasic F).2.2.2 E hE).2.1

end Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation
