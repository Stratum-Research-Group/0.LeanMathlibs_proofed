import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FlatTower
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberExtension
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DerivationExistence
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Thickening
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FirstBreak
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CyclicLayerOfPrime
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem fiber_extension : fiberExtension k p := exists_extension_of_fiber (finiteZeros (k := k) (p := p))

theorem stable_locus_dense : standardPropertyDatum k p :=
  derivation_exists (fiber_isClosed k p) (fiber_volume_eq k p) (fiber_homeomorph k p) universal_extension (exists_large_extension k p)
    (UniversalSplitting.exists_thickeningSubst (AdditiveCurves.Slices.exists_open_ball p))

theorem flat_of_isClosed_of_finite (hB : GlobalFrames.BreaksDeckGroup k p) : AffineSemistableModels.IsFlatChart k p :=
  flat_of_isClosed k p cyclicLayer_of_prime hB (fiber_extension k p) (stable_locus_dense k p)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
