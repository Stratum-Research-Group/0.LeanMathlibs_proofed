import Foliation.Compat.Torification.ToricLogRegularity
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Batteries.Tactic.Alias
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Torification
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def PresentationFamily.EquivAt {V : Desingularization.LogRegularModels.Model k K} (M : Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) (R : Subalgebra k K) : Prop :=
  ∀ p ∈ M.presentationsAt R, p.IsDefinedOver R
end Foliation.Compat.Torification
