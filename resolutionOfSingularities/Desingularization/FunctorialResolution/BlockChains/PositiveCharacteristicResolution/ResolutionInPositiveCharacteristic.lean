import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.PolydiscInvariance.StableChartDescent
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.FunctorialResolution.BlockChains.PositiveCharacteristicResolution.LocalRefinementOfStableCharts
namespace Desingularization.FunctorialResolution.BlockChains
universe u
theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.ResolutionTheorems.localRefinementUpToDim (h : _root_.Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) (k : Type u) [Field k] [_root_.Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalRefinementUpToDim k n :=
  _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.localRefinementUpToDim_of_existsStableChart h k p n (_root_.Desingularization.SemistableReduction.strong_embedded_local_uniformization k p n)
end Desingularization.FunctorialResolution.BlockChains
