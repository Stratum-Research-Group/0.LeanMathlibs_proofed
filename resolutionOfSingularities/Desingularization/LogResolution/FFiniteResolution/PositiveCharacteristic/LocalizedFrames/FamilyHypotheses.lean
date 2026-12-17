import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
structure FamilyHypotheses : Prop where
  seriesExpansion_exists : BallFamilies.PowerSeriesMapProperties k
  hSeriesHomExtension : BallFamilies.PowerSeriesHomExtensionLaws k
  gauss : BallFamilies.GaussNormProperties k
  tor : BallFamilies.TorusPresentationProperties k
  keep : BallFamilies.PreservationProperties k
  chainProperties : BallFamilies.ChainProperties k
  stability : BallFamilies.StabilityProperties k
  gaussPointProperties : BallFamilies.GaussPointProperties k
  taylorSubstitutionOfLogSubmersive : BallFamilies.TaylorSubstitutionOfLogSubmersive k
  liftTo : BallFamilies.ChainLiftsToEquivariant k
  chainLifts : BallFamilies.ChainLiftsToBlowup k
  extUp : BallFamilies.StrictStableIdealExtends k
  goodInv : BallFamilies.GoodSncLocusInvariant k
  homCoord : BallFamilies.ExistsHomogeneousLogCoord k
  normFin : BirationalSubalgebras.NormalizationFinite k
  normInv : BirationalSubalgebras.NormalizationInvariant k
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
