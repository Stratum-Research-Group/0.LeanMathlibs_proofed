import Desingularization.WeakFactorization.ToricChartMonomials.RegularParameters
import Desingularization.Statements
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricChartMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricChartData X N sg R D)

theorem parameter_eq_monomial (i : Fin T.numCoords) : T.coordinate i = X.monomial (T.exponentVectors (.inl i)) := rfl

theorem unit_eq_monomial (j : T.UnitIndex) : T.unit j = X.monomial (T.exponentVectors (.inr (.inl j))) := rfl

theorem monomial_eq_mul_sub_basisVector (e : Fin X.dim → ℤ) (t : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) :
    X.monomial e = X.monomial (T.exponentVectors t) * X.monomial (e - T.exponentVectors t) := by
  unfold ToricChart.monomial
  rw [← Units.val_mul, ← map_mul, ← ofAdd_add, add_sub_cancel]

end Desingularization.WeakFactorization.ToricChartMonomials
