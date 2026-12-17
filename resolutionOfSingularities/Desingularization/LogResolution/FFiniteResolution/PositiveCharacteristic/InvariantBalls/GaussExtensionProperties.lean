import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionOfComp
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussExtensionProperties_of_gaussBoundRules (hGaussBoundRules : GaussBoundRules k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) : GaussExtensionProperties k where
  ex := fun i v c η hV _ hc => GaussExtensionProperties.existsUnique_isGaussExtension hGaussBoundRules i v c η hV hc
  top := fun hV hG hc => GaussExtensionProperties.support_eq_top_iff_and_isUnitIn_vars hV hG hc
  fixesRadius_extension_iff := fun τ τ' => fun hV hG _ hρ hτ hE => GaussExtensionProperties.isInvariantUnderPolydisc_iff_of_isExtensionFixing hGaussBoundRules hPowerSeriesHomExtensionLaws hV hG τ τ' hρ hτ hE
  tor := fun τ' hV hG _ h1 h2 => GaussExtensionProperties.isInvariantUnderUnitPolydisc_of_isGaussExtension hGaussBoundRules hPowerSeriesHomExtensionLaws hV hG τ' h1 h2
  ofTor := fun τ' S _ hR hS hS' h1 h2 hF => GaussExtensionProperties.isGaussExtension_of_isInvariantUnderUnitPolydisc τ' S hR hS hS' h1 h2 hF
  trans := fun e => fun hV hV' hv1 hv2 hc => GaussExtensionProperties.isPureTranscendentalBy_comp_and_isGaussExtension_comp_iff e hV hV' hv1 hv2 hc
  extM := fun hV => GaussExtensionProperties.exists_isExtensionFixing_and_localPresentation hSA hPowerSeriesHomExtensionLaws hV

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
