import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ConjugateInvariantTrivial
open IntermediateField
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation.ConjugateInvariance
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion hiding isConjugateInvariantValuation_of_isSeparable
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isConjugateInvariantValuation_of_isSeparable {M : IntermediateField k Ω} (p : ℕ) [Fact p.Prime]
    (h : ∀ a b : Ω, IsSeparable M a → aeval b (minpoly M a) = 0 → w b = w a) : IsConjugateInvariantValuation w M := by
  obtain ⟨q, hq⟩ := ExpChar.exists k
  cases hq with
  | zero =>
    intro a b ha hb
    haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
    exact h a b (minpoly.irreducible ha).separable hb
  | prime hq' =>
    haveI := Fact.mk hq'
    exact Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion.isConjugateInvariantValuation_of_isSeparable q h

end Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation.ConjugateInvariance
