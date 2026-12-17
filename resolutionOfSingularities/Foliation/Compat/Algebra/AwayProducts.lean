import Foliation.Compat.Algebra.PowerInRadical
import Desingularization.SemistableReduction.LogChartAlgebra.AwayProducts
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
namespace Foliation.Compat.Algebra
open Desingularization.LogRegularModels Torification Patching Desingularization.SemistableReduction.BirationalAlgebra Algebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem prod_mem_and_isUnitIn_prod_and_mem_spanIn_of_away_le {A R : Subalgebra k K} (T : Finset K) (b : K → K) (X : Set K)
    (hb : ∀ t ∈ T, b t ∈ A ∧ IsUnitIn R (b t) ∧ b t * t ∈ spanIn A X) :
    (∏ t ∈ T, b t) ∈ A ∧ IsUnitIn R (∏ t ∈ T, b t) ∧
      ∀ R' : Subalgebra k K, away A (∏ t ∈ T, b t) ≤ R' → ∀ t ∈ T, t ∈ spanIn R' X :=
  Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.prod_mem_and_isUnitIn_prod_and_mem_spanIn_of_away_le
    T b X hb
end Foliation.Compat.Algebra
