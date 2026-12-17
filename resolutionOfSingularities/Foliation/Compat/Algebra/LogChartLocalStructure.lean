import Foliation.Compat.Algebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
section
variable (k : Type u) [Field k]
end
section
variable (k : Type u) [Field k]
end
section
variable (k : Type u) [Field k]
end
section
variable (k : Type u) [Field k]
end
section
variable (k : Type u) [Field k]
def InvariantIdealIsHomogeneous : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : TorusGrading k K j) (A : Subalgebra k K)
  (I : Set K), IsAffineChart A → G.IsInvariant A → I ⊆ A → spanIn A I = I →
  (∀ σ : K ≃ₐ[k] K, (∀ l, ∀ f ∈ G.pc l, ∃ c : k, σ f = algebraMap k K c * f) → ∀ f ∈ I, σ f ∈ I) →
  I = spanIn A {f | f ∈ I ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f}
end
end Foliation.Compat.Algebra
