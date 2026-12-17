import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.LogJacobian
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartEpsilonBound
import Desingularization.SemistableReduction.ChartsOfValuations.GaussExtensionRankTrdeg
import Desingularization.SemistableReduction.Charts.RegularCenterMonomializing
import Desingularization.SemistableReduction.Charts.TranscendenceDegreeBounds.TerminalOfLocalUniformization
import Desingularization.SemistableReduction.ChartsOfValuations.GaussTupleAtlas
import Desingularization.SemistableReduction.ChartsOfValuations.EpsilonNearnessLogJacobian
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.TrivialOnBase
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem existsRegularCenterMonomializing (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsRegularCenterMonomializing k Ω w :=
  _root_.Desingularization.SemistableReduction.Charts.existsRegularCenterMonomializing hw

theorem terminalOfLocalUniformization_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : TerminalOfLocalUniformization k Ω w :=
  terminalOfLocalUniformization hw (existsRegularCenterMonomializing hw) (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (existsSeparatingResidueBasis_of_isTrivialOnBase hw) (trdegEqOfRegularParameters_of_isTrivialOnBase hw) (existsMonogenicPresentation_of_isTrivialOnBase hw)
    (henselizationEqOfStandardPresentation_of_isTrivialOnBase hw) perronMultiplicative

end Desingularization.SemistableReduction.Charts.TrivialOnBase

