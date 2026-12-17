import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
structure FamilyLemmas : Prop where
  seriesExpansion_exists : BallFamilies.CoeffSpanProperties vk
  hSeriesExtension : BallFamilies.PowerSeriesExtensionProperties vk
  gauss : BallFamilies.GaussNormProperties vk
  tor : BallFamilies.TorusPresentationProperties vk
  keep : BallFamilies.CoeffPreservationProperties vk
  chainProperties : BallFamilies.ChainProperties vk
  stability : BallFamilies.StabilityProperties vk
  gaussPointProperties : BallFamilies.GaussPointProperties vk
  logSubmersive_taylor_substitution : BallFamilies.LogSubmersiveTaylorSubstitution vk
  liftTo : BallFamilies.ChainLiftsToEquivariant vk
  chainLifts : BallFamilies.ChainLiftsToBlowup vk
  extUp : BallFamilies.StrictlyStableIdealExtends vk
  goodInv : BallFamilies.GoodLocusInvariant vk
  homCoord : BallFamilies.ExistsHomogeneousLogCoord vk
  normFin : CommutativeAlgebra.NormalizationFinite vk
  normInv : CommutativeAlgebra.NormalizationGradingInvariant vk
  extLev : BallFamilies.ExtensionMapsFieldOfDefinitionToPowerSeries vk
  transLev : BallFamilies.TranslationMapsFieldOfDefinitionToPowerSeries vk
  coefFG : CommutativeAlgebra.CoeffSpanFGOfFiniteLevel vk
  move_of_level_maps_to_finite_level : CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
