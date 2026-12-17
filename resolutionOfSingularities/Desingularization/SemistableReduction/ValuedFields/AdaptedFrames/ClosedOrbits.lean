import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GaloisInvariants
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoordinateChange
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LocalHom
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockHom
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdaptedFrame
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.HasseDerivative
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionBijectivity
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckClass
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UnwoundNormalForm
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TransitionMapStabilizer
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CurveActionOfStabilizer
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.IntegralApproximation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Thickening
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InitialDatum
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem tangent_comparison : tangentComparison k p :=
  exists_coordinate_change (HullDynamics.ClosedFiniteLocus.fiber_isClosed k p) (HullDynamics.ClosedFiniteLocus.fiber_volume_eq k p) (HullDynamics.ClosedFiniteLocus.fiber_homeomorph k p)

theorem hom_point : pointHom k p :=
  exists_local_hom (tangent_comparison k p) (initialDatum_of_existsAdaptedBasis (AdditiveCurves.Slices.exists_open_ball p) (AdditiveCurves.Slices.taylor_expansion p))
    (UniversalSplitting.exists_thickeningSubst (AdditiveCurves.Slices.exists_open_ball p))

theorem hom_block : blockHom k p :=
  blockHom_of_valuationCompatibleFiber_of_fiberHom (HullDynamics.ClosedFiniteLocus.fiber_isClosed k p) (HullDynamics.ClosedFiniteLocus.fiber_homeomorph k p) (tangent_comparison k p) (hom_point k p)

theorem continuous_of_isClosed : MaximalExtensionProperties k p := substitution_bijective_of_injective HullDynamics.extension_tower_property

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction
