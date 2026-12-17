import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DenseHull
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiniteMapOfIntegral
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GaloisInvariantClosure
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TypeTwoPointConnectedness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiberConnectedness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MaximalImmediateExtension
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ClopenFiniteness
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem isConnected_locus : FibersConnected.{u} p :=
  fiber_isConnected exists_amalgamation isAlgClosed_closure exists_isAlgClosed_ambient_field
    (isConnected_of_dim_one mem_closure_of_galois_invariant (exists_finite_map_of_isIntegral tensor_mul)) exists_maximalImmediateExtension

include k in
theorem isClopen_finite_locus : GlobalFrames.ClopenOfFinite.{u} p :=
  GlobalFrames.isClopen_of_finite (k := k) (isConnected_locus p) exists_isAlgClosed_ambient_field exists_amalgamation

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
