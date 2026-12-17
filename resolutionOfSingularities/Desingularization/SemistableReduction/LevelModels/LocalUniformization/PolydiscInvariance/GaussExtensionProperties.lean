import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionOfComp
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem gaussExtensionProperties_of_coeffSpanProperties (hWeightedBoundProperties : WeightedBoundProperties vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hE : ExtensionMapsFieldOfDefinitionToPowerSeries vk) : GaussExtensionProperties vk where
  ex := fun i v c η hV _ hc => GaussExtensionProperties.existsUnique_isGaussExtension hWeightedBoundProperties i v c η hV hc
  top := fun hV hG hc => GaussExtensionProperties.support_eq_top_iff_and_isUnitIn_vars hV hG hc
  invariantWithRadius_iff := fun τ τ' => fun hV hG _ hρ hτ hE => GaussExtensionProperties.isInvariantUnderPolydisc_iff_of_isExtensionFixing hWeightedBoundProperties hPowerSeriesExtension hV hG τ τ' hρ hτ hE
  tor := fun τ' hV hG _ h1 h2 => GaussExtensionProperties.isInvariantUnderUnitPolydisc_of_scalesByUnit hWeightedBoundProperties hPowerSeriesExtension hV hG τ' h1 h2
  ofTor := fun τ' S _ hR hS hS' h1 h2 hF => GaussExtensionProperties.isGaussExtension_of_isInvariantUnderUnitPolydisc τ' S hR hS hS' h1 h2 hF
  trans := fun e => fun hV hV' hv1 hv2 hc => GaussExtensionProperties.isPurelyTranscendentalBy_comp_and_isGaussExtension_comp_iff e hV hV' hv1 hv2 hc
  extM := fun hV => GaussExtensionProperties.exists_isExtensionFixing_and_extendsPresentationFixingVars hSA hPowerSeriesExtension hV hE

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
