import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LocalRefinementOfDominatingModels
import Desingularization.FunctorialResolution.BlockChains.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
namespace Desingularization.SemistableReduction.LocalRefinement

universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.localRefinementUpToDim_of_hasLocalDominatingModels (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ)
    (hE : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.HasLocalDominatingModelsUpToDim k n) (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalRadiusModelUpToDim k n) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalRefinementUpToDim k n :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.localRefinementUpToDim_of_semistableReductionInputs (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.semistableReductionInputs k p n hE) (_root_.Desingularization.FunctorialResolution.BlockChains.LocalRefinement.LogRegularChartPropositions.exists_refinement_of_smaller_codim k p n hE) n hS hL

end Desingularization.SemistableReduction.LocalRefinement
