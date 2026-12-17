import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorProductExtension
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UniversalValuedField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberVolume
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberHomomorphism
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LinearCombinationDeterminant
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.HullPoints
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ExtensionTower
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ConstantDisplacement
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.NewtonLemma
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LatticeUniformLimit
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberPoints
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.WitnessInduction
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClopenFiniteFiberLocus
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PolynomialRootApproximation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Amalgamation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GradedPieceRoots
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem universal_extension : universalExtension.{u} := exists_universal_extension

theorem universal_embedding : universalEmbedding.{u} := exists_universal_embedding exists_isAlgClosed_ambient_field

theorem tensor_mul : tensorMul.{u} := tensorProduct_mul_compat

include p in
theorem exists_large_extension : largeExtension k := Desingularization.SemistableReduction.RegularModels.HullDynamics.exists_large_extension (p := p) universal_embedding

theorem exists_taylor_expansion : taylorExpansion.{u} p := exists_taylorExpansion

theorem fiber_isClosed : valuationCompatibleFiber k p := fiber_cycles_eq

theorem fiber_volume_eq : fiberVolume k p := Desingularization.SemistableReduction.RegularModels.HullDynamics.fiber_volume_eq

include p in
theorem fiber_homeomorph : fiberHom k := exists_fiber_hom (fiber_volume_eq k p) Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested

theorem generic_fiber_eq : genericFiber k p := exists_fiber_extension (fiber_volume_eq k p) Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested

include p in
theorem mem_hull_iff : hullPoints k := exists_points_in_hull (p := p) Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested (fiber_volume_eq k p)

theorem isClosed_tower : towerOfExtensions.{u} p := extension_tower_property

theorem constant_displacement_of_isClosed : constantDisplacement k p := constant_displacement (isClosed_tower p)

theorem isClosed_point : PointProperties k p := points_of_fiber

theorem witt_induction : witnessInduction k p := witnessInduction_of_pointProperties_of_amalgamation (isClosed_point k p) exists_amalgamation exists_isAlgClosed_ambient_field

theorem finite_of_isClopen : FiniteClopen k p :=
  isClopen_finite_fiber_locus (isClosed_point k p) (witt_induction k p) uniformLimit_exists exists_isAlgClosed_ambient_field isAlgClosed_closure

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
