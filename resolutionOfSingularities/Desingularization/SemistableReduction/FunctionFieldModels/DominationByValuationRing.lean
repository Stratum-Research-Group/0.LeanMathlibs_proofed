import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
open AlgebraicGeometry CategoryTheory
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

def EqOfDominatedByValuationRing : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x y : S) (O : Subalgebra k K), (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) → Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x) → Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra y) → x = y
end Desingularization.SemistableReduction.SchemeModels
