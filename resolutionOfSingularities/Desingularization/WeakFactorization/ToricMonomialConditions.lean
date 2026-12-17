import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.WeakFactorization.MonomialMembershipCondition
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

def MonomialsAreToric : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricPoint C R D), C.IsSmoothAt C.center →
  ∀ f ∈ _root_.Desingularization.LogRegularModels.monomials D R, ∃ q ∈ T.faceMonoid, _root_.Desingularization.LogRegularModels.IsUnitIn R (f / C.monomial q)

def SncRadicalPrincipal : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
  (R : Subalgebra k K), Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (fun R' => _root_.Desingularization.LogRegularModels.radical R' (π R')) R

end Desingularization.WeakFactorization
