import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.IntersectCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.LocalizationRegularModelOfPExpansion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionRegularity
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ApproximatingSubalgebra
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PIndependentClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PBasisCombinations
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem existsChartDenMonomialOfMultiplier_of_isCompleteValuation (p : ℕ) [Fact p.Prime] :
    ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsChartDenMonomialOfMultiplier p Ω w := by
  intro Ω _ _ _ w hc
  have hHat := completionIsRegularWithCoordsOfIsComplete_of_noetherianDimPrime (p := p) (Ω := Ω) (w := w) adicCompletionNoetherianDimPrime
  have hTP := PIndependenceInClosure.approximantsArePBasis (p := p) (Ω := Ω) (w := w)
  have hJ := existsMonomialPPowerDenominator (p := p) (Ω := Ω) (w := w)
  have hApprox := existsApproximatingSubalgebra_of_pBasis_monomialDen (p := p) (Ω := Ω) (w := w) hTP hJ
  have hLocRegularModel := localizationIsRegularModelOfPExpansion (p := p) (Ω := Ω) (w := w)
  have hRegularModelLoc := regularModelLocalization_of_localizationIsRegularModel (p := p) (Ω := Ω) (w := w) hc hHat hApprox hLocRegularModel
  exact existsChartDenMonomialOfMultiplier_of_regularModelLocalization (p := p) (Ω := Ω) (w := w) hRegularModelLoc

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
