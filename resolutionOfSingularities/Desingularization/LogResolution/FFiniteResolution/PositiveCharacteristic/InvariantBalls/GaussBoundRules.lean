import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BoundedOnPolydiscCompExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BoundedRootsOfMonic
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussBoundRules : GaussBoundRules k where
  mono := fun hF hρ ht => GaussBoundRules.isBoundedOnPolydisc_mono hF hρ ht
  nonneg := fun hF => GaussBoundRules.toFun_constantCoeff_le_of_isBoundedOnPolydisc hF
  const := fun hρ => GaussBoundRules.isBoundedOnPolydisc_C_and_X hρ
  add := fun hρ hF hG => GaussBoundRules.isBoundedOnPolydisc_add_and_sub hρ hF hG
  mul := fun hρ hF hG => GaussBoundRules.isBoundedOnPolydisc_mul hρ hF hG
  cancel := PolydiscWeights.toFun_coeff_mul_coeff_le_of_mul k
  inv := fun hρ hu hF => GaussBoundRules.isBoundedOnPolydisc_inv hρ hu hF
  subst := fun _ hρ' hF hc => GaussBoundRules.isBoundedOnPolydisc_subst hρ' hF hc
  dbl_iff := fun τ₁ τ₂ => GaussBoundRules.isBoundedOnPolydisc_compExpansion_iff τ₁ τ₂
  double_of_fixes := fun hρ' h1 h2 => GaussBoundRules.isBoundedOnPolydisc_compExpansion hρ' h1 h2
  word_fixes := fun l hl => GaussBoundRules.isInvariantUnderUnitPolydisc_wordExpansion l hl
  schwarz := fun hρ hρ' hc0 hc1 hF hz => GaussBoundRules.isBoundedOnPolydisc_scale_of_vanishing hρ hρ' hc0 hc1 hF hz
  integral := PolydiscWeights.isBoundedOnPolydisc_one_of_monic_eval_eq_zero k
  frac := fun τ => GaussBoundRules.isInvariantUnderPolydisc_of_isLocalizationOf τ
  scl_iff := fun hv => GaussBoundRules.isBoundedOnPolydisc_rescale_iff hv
  exists_deformation_eq_rescale := fun τ v hτ => GaussBoundRules.exists_isConstantCoeffSection_eq_rescaleFamily τ v hτ
  rp_const := fun r d => GaussBoundRules.radiusPow_const_eq_pow_degree r d
  gauss_iff := fun hF => GaussBoundRules.gaussNorm_le_iff_isBoundedOnPolydisc hF
  keeps := fun hw hρ hF => GaussBoundRules.isBoundedOnPolydisc_one_of_hasCoeffsIn hw hρ hF

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
