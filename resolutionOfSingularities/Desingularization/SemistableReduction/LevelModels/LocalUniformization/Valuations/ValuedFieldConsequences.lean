import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.AbhyankarInequality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.SpectralValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.AbhyankarInequality.AbhyankarInequality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.SemilinearInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.GroundValuationRing.GroundValuationRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationImmediate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselNewtonUnivariate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationConjugateInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.IntegralApproximationInvariance
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner

variable {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem henselizationIsImmediateField (hw : IsAdmissibleBase k Ω w) : HenselizationIsImmediateField k Ω w := henselizationIsImmediateField_of_isAdmissibleBase hw
theorem newtonPolygonRootCount (hw : IsAdmissibleBase k Ω w) : NewtonPolygonRootCount Ω w := newtonPolygonRootCount_of_isAdmissibleBase hw
theorem abhyankarInequality (hw : IsAdmissibleBase k Ω w) : ValuationChartsAndHenselization.AbhyankarInequality k Ω w := abhyankarInequality_of_isAdmissibleBase hw
theorem rationalRankResidueTrdegProperties (hw : IsAdmissibleBase k Ω w) : RationalRankResidueTrdegProperties k Ω w := rationalRankResidueTrdegProperties_of_abhyankarInequality hw (abhyankarInequality hw)
theorem conjugateInvariantHenselianIntegral (hw : IsAdmissibleBase k Ω w) : ConjugateInvariantHenselianIntegral k Ω w := conjugateInvariantHenselianIntegral_of_isAdmissibleBase hw
theorem henselizationGeneratedByHenselRoot (hw : IsAdmissibleBase k Ω w) : HenselizationGeneratedByHenselRoot k Ω w := henselizationGeneratedByHenselRoot_of_isAdmissibleBase hw (henselizationIsImmediateField hw)

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

theorem henselizationIsConjugateInvariant (hw : IsAdmissibleBase k Ω w) : HenselizationIsConjugateInvariant k Ω w := henselizationIsConjugateInvariant_of_isAdmissibleBase (p := p) hw (henselizationIsImmediateField hw)
theorem henselNewtonUnivariate (hw : IsAdmissibleBase k Ω w) : HenselNewtonUnivariate k Ω w :=
  henselNewtonUnivariate_of_isAdmissibleBase hw (henselizationIsImmediateField hw) (newtonPolygonRootCount hw) (henselizationIsConjugateInvariant p hw)
theorem henselizationProperties (hw : IsAdmissibleBase k Ω w) : ValuationChartsAndHenselization.HenselizationProperties k Ω w :=
  henselizationProperties_of_isAdmissibleBase hw (henselizationIsImmediateField hw) (henselNewtonUnivariate p hw) (henselizationIsConjugateInvariant p hw) (conjugateInvariantHenselianIntegral hw)

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner
