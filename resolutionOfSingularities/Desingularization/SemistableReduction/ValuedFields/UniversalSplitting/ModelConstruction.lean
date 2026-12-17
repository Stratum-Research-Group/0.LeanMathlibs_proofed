import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ClosedRootSets
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SubstitutionBound
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ConstantFibers
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuotientBaseChange
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LinearCoordinateChange
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlowExistence
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FlatBaseChangeHom
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.AbsoluteValueExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ResidueLift
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PthPowerCriterion
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SemistableModel
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.NilpotentSlice
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.MonomialBasis
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InitialExpansion
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.OrderBound
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SeparableLift
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.VisibleChart
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SemistableCoordinates
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.StandardCoordinates
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ZeroLocusExistence
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.FiniteExtensionTower
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.LeafFiber
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.SeparablePrimitiveElement
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.NonnegativeExponent
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FlatTower
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.StandardBaseChange
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.FormalModel
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InitialDatum
universe u

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SemistableModelExistence

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus

variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem roots_exist : ExistsFibrationExtensionPurelyInseparable k p :=
  isClosed_allRoots (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_volume_eq k p) (fiber_homeomorph k p)

theorem exists_root_polynomial : AffineSemistableModels.chartPolynomial k p :=
  isClosed_polynomialRoots (fiber_isClosed k p) (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_volume_eq k p) (fiber_homeomorph k p)

theorem baseChange_stable : AffineSemistableModels.StandardBaseChange k p :=
  AffineSemistableModels.isStandard_baseChange AffineSemistableModels.exists_retraction

theorem exists_hom_base : HomsAgreeOnBase k p :=
  hom_baseChange intermediateField_isSeparable (fiber_isClosed k p) (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_volume_eq k p) (fiber_homeomorph k p)

theorem injective_of_flat : InjectiveOfFlat k p :=
  flat_injective quotientPoints_of_charP quotient_isBaseChange (baseChange_stable k p)

theorem flat_of_hom : IsFlatMorphism k p :=
  hom_flat intermediateField_isSeparable (fiber_isClosed k p) (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_volume_eq k p) (fiber_homeomorph k p) hasConstantFibers_of_charP
    quotientPoints_of_charP quotient_isBaseChange (baseChange_stable k p)

theorem blowup_base : transformedBasis k p :=
  monomials_isBasis (exists_hom_base k p) (injective_of_flat k p)

theorem exists_flow : ExistsFlow k p :=
  exists_isFlow (exists_hom_base k p) (injective_of_flat k p)

theorem center_isLine : CenterIsLine k p :=
  exists_linear_change_of_coordinates powerSeries_subst_bound (injective_of_flat k p) (exists_hom_base k p) intermediateField_isSeparable (fiber_isClosed k p)

theorem exists_lift : liftSeries k p :=
  exists_separable_lift (center_isLine k p) (fiber_isClosed k p)

theorem exists_initial_model : ExistsInitialData k p :=
  exists_initialExpansion exists_amalgamation (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.exists_large_extension k p) (exists_taylor_expansion p)

theorem stable_coordinates : specializationCoord k p :=
  exists_standardCoordinates (exists_taylor_expansion p) (blowup_base k p)

theorem ideal_descends : IdealDescends k p :=
  exists_descent_of_frobenius intermediateField_isSeparable (fiber_isClosed k p) (roots_exist k p)

theorem exists_model (hO : ExistsAdaptedBasis k p) (hT : TaylorExpansion k p) : ExistsModification k p :=
  semistableModel_exists intermediateField_isSeparable (exists_thickeningSubst hO) (initialDatum_of_existsAdaptedBasis hO hT) (fiber_isClosed k p) (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_volume_eq k p)

theorem visible_preimage (hO : ExistsAdaptedBasis k p) (hT : TaylorExpansion k p) : VisibleChartPredatum k p :=
  visibleChartPredatum_of_isOrdinaryValuation exists_order_bound (isPthPower_of_forall_partialDeriv_eq_zero (hasBasis_nhds k p) slice_isNilpotent) (exists_model k p hO hT)
    (exists_hom_base k p) (hasBasis_nhds k p)

theorem input_ideal (h3 : DimensionThree.SemistableReductionDimThree.{u} p) : JacobianHypothesis k p :=
  residue_lift_exists h3 absoluteValue_extends (exists_lift k p) (AffineSemistableModels.residueField_extension_finite (exists_taylor_expansion p))

theorem leaf_fiber (hL : ExistsLeaf k p) : leafFiber k p :=
  leafFiber_of_existsFiniteTower (exists_finite_extensionTower (isClosed_tower p) hasConstantFibers_of_charP) hL (exists_hom_base k p) (injective_of_flat k p)
    (center_isLine k p) (roots_exist k p) intermediateField_isSeparable (fiber_isClosed k p) (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.exists_large_extension k p)

theorem exists_zeroSet (h4 : AffineSemistableModels.ChartAlgebra k p) : ExistsReductionSetting k p :=
  zeroLocus_exists (stable_coordinates k p) h4 (blowup_base k p)

theorem semistableReduction (h4 : AffineSemistableModels.ChartAlgebra k p) (hN : NonnegativeSeries k p) : ExistsExponent k p :=
  existsExponent_of_nonnegativeSeries (action_compatible (stable_coordinates k p) h4 (blowup_base k p)) hN (blowup_base k p)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SemistableModelExistence
