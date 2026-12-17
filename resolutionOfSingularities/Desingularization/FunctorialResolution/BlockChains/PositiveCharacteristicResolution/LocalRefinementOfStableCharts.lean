import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LocalRefinementOfStableCharts
import Desingularization.FunctorialResolution.BlockChains.PositiveCharacteristicResolution.LocalRefinementOfDominatingModels
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.ProjectiveResolutionValuedFields
namespace Desingularization.SemistableReduction.LocalRefinement

universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.localRefinementUpToDim_of_existsStableChart (hExistsStableChartAdapted : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) (hE : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalRefinementUpToDim k n :=
  _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.localRefinementUpToDim_of_hasLocalDominatingModels k p n hE (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ProjectiveResolution.hasLocalDominatingModelsUpToDim k p n hE hExistsStableChartAdapted) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.LocalInduction.allLocalCases k p n hE hExistsStableChartAdapted)

end Desingularization.SemistableReduction.LocalRefinement
