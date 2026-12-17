import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiniteFlatTower
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DeckGroupBreaking
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable (k : Type u) [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem exists_breaksDeckGroup : GlobalFrames.BreaksDeckGroup k p :=
  breaksDeckGroup_of_finiteZeros (finiteZeros (k := k) (p := p)) firstBreak_of_prime (exists_taylor_expansion p) newton_lemma (fiber_extension k p)

theorem flat_of_isClosed_of_dense : AffineSemistableModels.IsFlatChart k p := flat_of_isClosed_of_finite k p (exists_breaksDeckGroup k p)

end Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus
