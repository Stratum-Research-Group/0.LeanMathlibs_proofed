import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClopenFiniteLocus
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UniformBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UnipotentMonodromy
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdditiveCurve
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem isUnipotent_curve : DimensionThree.UnipotentCurve.{u} p := DimensionThree.unipotentMonodromy_curve additiveCurve_exists

theorem isClosed_hull : AffineSemistableModels.ConvexHullProperty k p := hull_dense k p (isUnipotent_curve p)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
