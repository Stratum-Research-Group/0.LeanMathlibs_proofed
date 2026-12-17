import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ChartExistence
import Desingularization.SemistableReduction.PolydiscInvariance.StableChartDescent
namespace Desingularization.SemistableReduction.CubeTranslations
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
theorem visibleCoordinateChartsOnGaussExtension_of_charP (n p : ℕ) [Fact p.Prime] [CharP k p] (hE : Desingularization.AbsorbingWords.ExistsHahnEmbedding.{u}) (hB : Desingularization.SemistableReduction.EquivariantActions.LargeAndComplete.{u})
    (hStableChartAllAmbients : ExistsStableChartAdaptedToAxesInAllAmbients.{u}) (hMonomialUniformization : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n) (hWeightedBoundProperties : WeightedBoundProperties k) (hGaussExtensionProperties : GaussExtensionProperties k) (hRS : RegularChartLogCoordCorrespondence k) (hAW : CarriedDeformationsSeparablyAlgebraic k)
    (hVariableTorusIsFamily : VariableTorusIsFamily k) : VisibleCoordinateChartsOnGaussExtension k n :=
  visibleCoordinateChartsOnGaussExtension k n p hE hB hStableChartAllAmbients hMonomialUniformization hWeightedBoundProperties hGaussExtensionProperties hRS hAW hVariableTorusIsFamily
end Desingularization.SemistableReduction.CubeTranslations
