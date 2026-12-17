import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerApproximationOfUnstableDiscs
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerApproximation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ApproxByPowerSpan
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.GaussNormOfRoots
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RefinedChartWithMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerLemma
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RecenteringStepConstruction
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinNearestRootInvariants
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinRootFieldInvariants
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem existsRecentreOrAdjoinStepFullOverField (p : ℕ) [Fact p.Prime] : ExistsRecentreOrAdjoinStepFullOverField.{u} p :=
  existsRecentreOrAdjoinOverField_of_unstableDiscsSuccessor_of_preparedSuccessor (p := p)
    (existsRecentreOrAdjoinData_of_distToAlgebraicNotAttained (p := p) (distToAlgebraicNotAttained p) (existsRefinedChartWithMonomials (p := p)) (zerosIntegralOverCompletion_of_prime p)
      (existsKrasnerApproximationOfUnstableDiscs (p := p)))
    (unstableDiscsSuccessor_of_zerosAreAlgebraic (p := p) (existsRecentreStep_of_thickInvariants (p := p) (thickInvariants_of_adjoinNearestRoot (p := p))) zeros_isAlgebraic)
    (preparedSuccessor_of_existsChartOverAlgebraWithMonomials (p := p) (adjoinRootField_hasStateInvariants (p := p)) (existsChartOverAlgebraWithMonomials (p := p)))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
