import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeriesPoles
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartRingMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.McCoyTheorem
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussNormDivisibility
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalIdempotent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
noncomputable section

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

theorem seriesPoleDivisibility (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SeriesPoleDivisibility k Ω := by
  intro _ _ _ hB L C N a j hGa z hz _ hzF d s μ hd hμ hμR hsum hT hs e
  have hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground
  have hN := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hg
  exact CoefficientSlices.pow_mul_coeff_div_mem_ring_of_mem_localHenselization (existsProductChart hg) (chartHenselizationIsLocalIdempotent_of_chartRingsNormal hg hN)
    (CoefficientSlices.existsPowDivByMonomial_of_monomialProperties (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.monomialProperties hg))
    (CoefficientSlices.memChartRingOfMemHenselization_of_chartRingsNormal hN (henselizationHasPrimitiveHenselRoot_of_chartRingsNormal hN)) (CoefficientSlices.gaussNormDividesCoeffs_of_mcCoyTheoremUnitCoeff CoefficientSlices.mcCoyTheoremUnitCoeff)
    L C N a j hGa z hz hzF d s μ hd hμ hμR hsum hT hs e

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
