import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseOrderReduction
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
namespace Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
structure FamilyResults : Prop where
  seriesExpansion_exists : BallFamilies.CoeffSpanProperties k
  hDeformationExtension : BallFamilies.DeformationExtensionProperties k
  gauss : BallFamilies.GaussNormProperties k
  tor : BallFamilies.HasTorusPresentations k
  keep : BallFamilies.CoeffPreservationProperties k
  chainProperties : BallFamilies.PresentationChainWordProperties k
  stability : BallFamilies.StableIdealSheafProperties k
  gaussPointProperties : BallFamilies.GaussPointGenerizationProperties k
  logSubmersiveTaylorSubstitution : BallFamilies.LogSubmersiveTaylorSubstitution k
  liftTo : BallFamilies.ChainLiftsToEquivariant k
  chainLifts : BallFamilies.ChainLiftsToBlowupOpen k
  extUp : BallFamilies.ExtendStrictlyStableIdeal k
  goodInv : BallFamilies.GoodLocusInvariant k
  homCoord : BallFamilies.ExistsHomogeneousLogCoord k
  normFin : BirationalAlgebra.NormalizationFinite k
  normInv : BirationalAlgebra.NormalizationInvariant k
end Desingularization.SemistableReduction.Cubes
