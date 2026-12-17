import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.PolydiscBoundsUnderExpansion
import Desingularization.SemistableReduction.PolydiscInvariance.IntegralElementBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem weightedBoundProperties : WeightedBoundProperties k where
  mono := fun hF hρ ht => WeightedBoundProperties.isBoundedOnPolydisc_mono hF hρ ht
  nonneg := fun hF => WeightedBoundProperties.toFun_constantCoeff_le_and_nonneg hF
  const := fun hρ => WeightedBoundProperties.isBoundedOnPolydisc_C_and_X hρ
  add := fun hρ hF hG => WeightedBoundProperties.isBoundedOnPolydisc_add_and_sub hρ hF hG
  mul := fun hρ hF hG => WeightedBoundProperties.isBoundedOnPolydisc_mul hρ hF hG
  cancel := WeightedLeadingTerms.toFun_coeff_mul_le_of_isBoundedOnPolydisc_mul k
  inv := fun hρ hu hF => WeightedBoundProperties.isBoundedOnPolydisc_inv hρ hu hF
  subst := fun _ hρ' hF hc => WeightedBoundProperties.isBoundedOnPolydisc_subst hρ' hF hc
  dbl_iff := fun τ₁ τ₂ => WeightedBoundProperties.isBoundedOnPolydisc_compExpand_iff τ₁ τ₂
  doubleSeries_of_preservesRadius := fun hρ' h1 h2 => WeightedBoundProperties.isBoundedOnPolydisc_compExpand hρ' h1 h2
  invariant_word := fun l hl => WeightedBoundProperties.isInvariantUnderUnitPolydisc_composeList l hl
  schwarz := fun hρ hρ' hc0 hc1 hF hz => WeightedBoundProperties.isBoundedOnPolydisc_mul_radius_of_coeff_eq_zero hρ hρ' hc0 hc1 hF hz
  integral := WeightedLeadingTerms.isBoundedOnPolydisc_one_of_monic_eval_eq_zero k
  frac := fun τ => WeightedBoundProperties.isInvariantUnderPolydisc_of_isLocalizationOf τ
  scl_iff := fun hv => WeightedBoundProperties.isBoundedOnPolydisc_rescale_iff hv
  exists_deformation_eq_rescale := fun τ v hτ => WeightedBoundProperties.exists_isDeformation_eq_rescaleSeries τ v hτ
  rp_const := fun r d => WeightedBoundProperties.radiusPow_const_eq_pow_degree r d
  gauss_iff := fun hF => WeightedBoundProperties.gaussNorm_le_iff_isBoundedOnPolydisc hF
  keeps := fun hw hρ hF => WeightedBoundProperties.isBoundedOnPolydisc_one_of_hasCoeffsIn hw hρ hF

end Desingularization.SemistableReduction.CubeTranslations
