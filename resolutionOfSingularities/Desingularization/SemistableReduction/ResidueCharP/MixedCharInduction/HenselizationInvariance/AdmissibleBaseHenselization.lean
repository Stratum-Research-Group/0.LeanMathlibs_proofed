import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation.AdmissibleBase

open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations hiding henselizationIsConjugateInvariant_of_isAdmissibleBase
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner hiding henselizationIsConjugateInvariant henselizationProperties henselNewtonUnivariate

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

variable (p : ℕ) [Fact p.Prime]

include p

theorem henselizationIsConjugateInvariant_of_isAdmissibleBase (hw : IsAdmissibleBase k Ω w) : HenselizationIsConjugateInvariant k Ω w :=
  henselizationIsConjugateInvariant_of_isImmediateField (p := p) hw (henselizationIsImmediateField hw)

theorem henselNewtonUnivariate_of_isAdmissibleBase (hw : IsAdmissibleBase k Ω w) : HenselNewtonUnivariate k Ω w :=
  Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.henselNewtonUnivariate_of_isAdmissibleBase hw (henselizationIsImmediateField hw) (newtonPolygonRootCount hw) (henselizationIsConjugateInvariant_of_isAdmissibleBase p hw)

theorem henselizationProperties_of_isAdmissibleBase (hw : IsAdmissibleBase k Ω w) : ValuationChartsAndHenselization.HenselizationProperties k Ω w :=
  Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.henselizationProperties_of_isAdmissibleBase hw (henselizationIsImmediateField hw) (henselNewtonUnivariate_of_isAdmissibleBase p hw) (henselizationIsConjugateInvariant_of_isAdmissibleBase p hw) (conjugateInvariantHenselianIntegral hw)

end Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation.AdmissibleBase
