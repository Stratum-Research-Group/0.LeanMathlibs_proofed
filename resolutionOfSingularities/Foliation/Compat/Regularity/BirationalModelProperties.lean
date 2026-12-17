import Foliation.Compat.Resolution.PerfectBaseField
import Foliation.Compat.Regularity.FunctionFieldModel
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

namespace Foliation.Compat.Regularity
open Desingularization.LogRegularModels Torification
universe u
variable (k : Type u) [Field k]
def ValuationCentresExist : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusInvariantPair k K j) (W : Model k K),
  IsNormalVariety W → (∀ R ∈ W, ∃ R₀ ∈ F.X, Dominates R R₀) →
  ∀ R ∈ W, (1 : K) ∉ pullback F.X F.π R → ∃ w ∈ F.link, w.HasCenter R
end Foliation.Compat.Regularity
