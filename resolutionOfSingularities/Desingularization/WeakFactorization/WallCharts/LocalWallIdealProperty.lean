import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

section
variable (k : Type u) [Field k] [PerfectField k]

def WallIdealLocal : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L),
  S.Admissible → ∀ x ∈ S.wallSpace.space, ∀ R : Subalgebra k K, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → _root_.Desingularization.LogRegularModels.Dominates R x → ∀ l, S.weightIdeal l R = chartWeightIdeal (S.chamberIndex x) l R
end

end Desingularization.WeakFactorization.WallCharts
