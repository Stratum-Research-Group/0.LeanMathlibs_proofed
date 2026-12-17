import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensionCancellation
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem gaussExtensionProperties_of_weightedBoundProperties (hWeightedBoundProperties : WeightedBoundProperties k) (hSA : CoeffSpanProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) : GaussExtensionProperties k where
  ex := fun i v c η hV _ hc => GaussExtensionProperties.existsUnique_isGaussExtension hWeightedBoundProperties i v c η hV hc
  top := fun hV hG hc => GaussExtensionProperties.ring_eq_top_iff_and_isUnitIn hV hG hc
  invariantRadius_iff := fun τ τ' => fun hV hG _ hρ hτ hE => GaussExtensionProperties.isInvariantUnderPolydisc_iff_of_extendsFixing hWeightedBoundProperties hDeformationExtensionProperties hV hG τ τ' hρ hτ hE
  tor := fun τ' hV hG _ h1 h2 => GaussExtensionProperties.isInvariantUnderUnitPolydisc_of_isGaussExtension hWeightedBoundProperties hDeformationExtensionProperties hV hG τ' h1 h2
  ofTor := fun τ' S _ hR hS hS' h1 h2 hF => GaussExtensionProperties.isGaussExtension_of_isInvariantUnderUnitPolydisc τ' S hR hS hS' h1 h2 hF
  trans := fun e => fun hV hV' hv1 hv2 hc => GaussExtensionProperties.isGaussExtension_comp_iff e hV hV' hv1 hv2 hc
  extM := fun hV => GaussExtensionProperties.exists_extendsFixing_and_inducesFixing hSA hDeformationExtensionProperties hV

end Desingularization.SemistableReduction.CubeTranslations
