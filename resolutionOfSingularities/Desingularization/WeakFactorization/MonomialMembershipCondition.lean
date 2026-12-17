import Desingularization.WeakFactorization.Wall.GradedExtensionsAndWalls
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

def ToricPointMonomialMemIff : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (C : ToricChart k K)
  (R : Subalgebra k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricPoint C R D), C.IsSmoothAt C.center → ∀ m : Fin C.dim → ℤ, C.weight m = 0 →
  (C.monomial m ∈ R ↔ m ∈ (T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) : AddSubmonoid (Fin C.dim → ℤ)))

end Desingularization.WeakFactorization
