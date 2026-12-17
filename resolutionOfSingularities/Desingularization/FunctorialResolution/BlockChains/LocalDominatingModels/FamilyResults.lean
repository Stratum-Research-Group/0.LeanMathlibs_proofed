import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseOrderReduction
namespace Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults : Prop where
  seriesExpansion_exists : BallFamilies.CoeffSpanProperties k
  hDeformationExtension : BallFamilies.DeformationExtensionProperties k
  gauss : BallFamilies.GaussNormProperties k
  tor : BallFamilies.HasTorusPresentations k
  keep : BallFamilies.CoeffPreservationProperties k
  chainProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k
  stability : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k
  gaussPointProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k
  logSubmersiveTaylorSubstitution : BallFamilies.LogSubmersiveTaylorSubstitution k
  liftTo : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToEquivariant k
  chainLifts : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToBlowupOpen k
  extUp : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExtendStrictlyStableIdeal k
  goodInv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k
  homCoord : BallFamilies.ExistsHomogeneousLogCoord k
  normFin : BirationalAlgebra.NormalizationFinite k
  normInv : BirationalAlgebra.NormalizationInvariant k
end Desingularization.SemistableReduction.Cubes
