import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ActionComposition
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TeichmullerLift
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftExistence
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TeichmullerLimit
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TateAlgebraMap
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PurelyInseparableBasis
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LocalOrthogonalBasis
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Specialization
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UpperTriangularCanonicalForm
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CanonicalForm
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialCoordinates
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightRepresentation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RootExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.NonnegativeCount
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedInverse
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UnitCriterion
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftOfReduction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ContinuousGroupAction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FormalCoordinateChange
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ContinuousSeriesEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialOfReduction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ArcSmulInverse
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.LinearCompactness
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClosedFibers
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.StableTensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem isPretransitive_of_preimage : NormalizedPreArcToAction k p := by
  exact exists_action_of_preaction (AdditiveCurves.Slices.exists_open_ball p) (AdditiveCurves.Slices.taylor_expansion p) (AdditiveCurves.Slices.smul_of_arc p)
    (AdditiveCurves.Slices.inv_mem_of p HullDynamics.ClosedFiniteLocus.universal_extension) HullDynamics.ClosedFiniteLocus.universal_embedding HullDynamics.ClosedFiniteLocus.universal_extension

theorem finite_invariants : ExistsSemistableReduction k p := by
  exact exists_teichmullerLift
    (exists_lift existsUnique_of_cauchy (phi_of_tateAlgebra tateAlgebra_spec) (isLocalOrthogonalBasis_of_isGaussOrthogonalBasis exists_pBasis_of_purelyInseparable))

theorem isPretransitive_units : transitionMap k p := by
  exact isUnit_of_residue_ne_zero GlobalFrames.exists_generator

theorem invariants_of_gamma : orthogonalBasisDataOfCurveAction k p := by
  exact exists_lift_of_reduction (exists_root_extension_of_isComplete tateAlgebra_spec) (exists_hasBoundedCoeffs_inverse HullDynamics.unitSeries_eq) (isPretransitive_units k p) exists_polynomial_coordinates
    (exists_canonical_form p exists_specialization (exists_canonical_form_upperTriangular exists_specialization)) exists_representation HullDynamics.ClosedFiniteLocus.universal_extension

theorem smul_galois : groupAction k p := by
  exact groupAction_spec (invariants_of_gamma k p) (finite_invariants k p) (isPretransitive_of_preimage k p)

theorem count_nonneg : countNonneg k p := by
  exact Desingularization.SemistableReduction.RegularModels.AnalyticFrame.count_nonneg tateAlgebra_spec

theorem isUnit_of_semistable : ofLiftedReductionData k p := by
  exact exists_formal_coordinate_change HullDynamics.exists_taylorExpansion

theorem count_eq_card : countSet k p := by
  exact continuous_series_eval HullDynamics.unitSeries_eq GeometricFields.exists_root_of_nested

theorem exists_gamma (hK : AffineSemistableModels.ConstantExtension k p) (hB : AffineSemistableModels.BallContainment k p) : AffineSemistableModels.ValueGroupCondition k p := by
  exact exists_polynomial_of_reduction (isUnit_of_semistable k p) (count_eq_card k p) (groupAction_of_continuous (count_nonneg k p) exists_representation) (smul_galois k p)
    AffineSemistableModels.tensorProductStable hK hB

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
