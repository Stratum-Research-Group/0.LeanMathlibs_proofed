import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundedComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffProductBound
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem weightedBoundProperties : WeightedBoundProperties vk where
  mono := fun hF hρ ht => WeightedBoundProperties.isBoundedOnPolydisc_mono hF hρ ht
  nonneg := fun hF => WeightedBoundProperties.toFun_constantCoeff_le_and_nonneg hF
  const := fun hρ => WeightedBoundProperties.isBoundedOnPolydisc_C_and_X hρ
  add := fun hρ hF hG => WeightedBoundProperties.isBoundedOnPolydisc_add_and_sub hρ hF hG
  mul := fun hρ hF hG => WeightedBoundProperties.isBoundedOnPolydisc_mul hρ hF hG
  cancel := WeightedLeadingTerm.toFun_coeff_mul_coeff_le_of_isBoundedOnPolydisc_mul vk
  inv := fun hρ hu hF => WeightedBoundProperties.isBoundedOnPolydisc_inv hρ hu hF
  subst := fun _ hρ' hF hc => WeightedBoundProperties.isBoundedOnPolydisc_subst hρ' hF hc
  dbl_iff := fun τ₁ τ₂ => WeightedBoundProperties.isBoundedOnPolydisc_composeExpansions_iff τ₁ τ₂
  double_of_fixes := fun hρ' h1 h2 => WeightedBoundProperties.isBoundedOnPolydisc_composeExpansions hρ' h1 h2
  fixes_word := fun l hl => WeightedBoundProperties.isInvariantUnderUnitPolydisc_expansionOfList l hl
  schwarz := fun hρ hρ' hc0 hc1 hF hz => WeightedBoundProperties.isBoundedOnPolydisc_shrink_of_vanishing hρ hρ' hc0 hc1 hF hz
  integral := WeightedLeadingTerm.isBoundedOnPolydisc_one_of_monic_eval_eq_zero vk
  frac := fun τ => WeightedBoundProperties.isInvariantUnderPolydisc_of_isLocalizationOf τ
  scl_iff := fun hv => WeightedBoundProperties.isBoundedOnPolydisc_rescale_iff hv
  exists_deformation_eq_rescale := fun τ v hτ => WeightedBoundProperties.exists_isDeformationMap_rescaleBy τ v hτ
  rp_const := fun r d => WeightedBoundProperties.radiusPow_const r d
  gauss_iff := fun hF => WeightedBoundProperties.gaussNorm_le_iff_isBoundedOnPolydisc hF
  keeps := fun hw hρ hF => WeightedBoundProperties.isBoundedOnPolydisc_one_of_hasCenter hw hρ hF

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
