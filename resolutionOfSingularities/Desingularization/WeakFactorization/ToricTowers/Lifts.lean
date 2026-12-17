import Desingularization.WeakFactorization.ToricCharts.Enlargement.LogMonomialLift
import Desingularization.WeakFactorization.ToricCharts.Enlargement.CoefficientFamilyLift
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers

universe u

theorem coefficientFamilyLift (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.CoefficientFamilyLift k := by
  exact ToricTowers.coefficientFamilyLift' k

theorem logMonomialLift (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.LogMonomialLift k := by
  exact ToricTowers.logMonomialLift' k

end Desingularization.WeakFactorization.ToricTowers
