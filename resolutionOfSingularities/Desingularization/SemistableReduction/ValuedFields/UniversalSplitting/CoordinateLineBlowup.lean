import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ModelConstruction
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.CoordinateLine
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.UniversalSplitting
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Extension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SemistableDescent
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Properness
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ConeBound
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationCount
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.StableTensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SemistableModelExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem exists_leaf : ExistsLeaf k p :=
  exists_extension splitsUniversallyAtPoints_of_infinitePerfectField (isClosed_tower p)

theorem isNormal (hR : BoundaryGrowthBound k) : NonnegativeSeries k p :=
  semistable_descent (isProper (p := p) hR AdditiveNormalForm.exists_cone_bound (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.exists_large_extension k p)) (injective_of_flat k p) (flat_of_hom k p)
    (exists_hom_base k p) (fiber_isClosed k p) (blowup_base k p) (stable_coordinates k p)

theorem blowup_toGlobal : AnalyticFrame.curveActionDataOfEquivariant k p :=
  AnalyticFrame.curveActionDataOfEquivariant_of_betaStabilizer (AnalyticFrame.betaStabilizer_of_transitionMap (AnalyticFrame.DeckTransformationAction.isPretransitive_units k p)) AnalyticFrame.exists_representation
    (AnalyticFrame.isUnwound_matrixGroup_field p AnalyticFrame.exists_normal_form_over_field) HullDynamics.unitSeries_eq HullDynamics.exists_taylorExpansion

theorem coordinateLineDomain (hR : BoundaryGrowthBound k) (h3 : DimensionThree.SemistableReductionDimThree.{u} p) (hH : AffineSemistableModels.ConvexHullProperty k p) (h4 : AffineSemistableModels.ChartAlgebra k p)
    (hK : AffineSemistableModels.ConstantExtension k p) : AffineSemistableModels.CoordinateLineDomain k p :=
  coordinateLineDomain_of_existsSemistableReduction (exists_flow k p) (exists_initial_model k p) exists_semistableCoordinates (leaf_fiber k p (exists_leaf k p))
    (visible_preimage k p (AdditiveCurves.Slices.exists_open_ball p) (AdditiveCurves.Slices.taylor_expansion p)) (exists_lift k p) (input_ideal k p h3) exists_separable_primitiveElement
    (exists_zeroSet k p h4) (semistableReduction k p h4 (isNormal k p hR)) (ideal_descends k p) fiberConnectedComponents_of_charP (baseChange_stable k p) hH h4 (Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_volume_eq k p)
    (fiber_homeomorph k p) (AnalyticFrame.DeckTransformationAction.isUnit_of_semistable k p) hK AffineSemistableModels.tensorProductStable (blowup_toGlobal k p) (AnalyticFrame.DeckTransformationAction.invariants_of_gamma k p)
    (AnalyticFrame.DeckTransformationAction.finite_invariants k p) (AnalyticFrame.DeckTransformationAction.isPretransitive_of_preimage k p)

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SemistableModelExistence
