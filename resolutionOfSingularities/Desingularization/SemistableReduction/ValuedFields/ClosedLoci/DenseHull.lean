import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DenseFlatTower
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.AttainedNormDensity
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.StabilizerAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralDegreeBound
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem dense_locus : HullDense k :=
  isDense (fiber_volume_eq k p) (generic_fiber_eq k p) tensor_mul universal_embedding GlobalFrames.exists_generator Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested

theorem isClosed_stabilizer : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.stabilizer.{u} p := stabilizer_of_ambientAlgebraicClosure exists_isAlgClosed_ambient_field degree_bound_of_isIntegral

theorem hull_eq_of_finite (hU : DimensionThree.UnipotentCurve.{u} p) : ExistsHull k :=
  hull_eq k p norm_attained (dense_locus k p) hU (isClosed_stabilizer p)

theorem hull_dense (hU : DimensionThree.UnipotentCurve.{u} p) : AffineSemistableModels.ConvexHullProperty k p :=
  bounded_substitution_invertible (hull_eq_of_finite k p hU) (mem_hull_iff k p) (fiber_volume_eq k p) (exists_large_extension k p)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
