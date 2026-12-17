import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.CompatibleModels
open AlgebraicGeometry CategoryTheory
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def EqOfValuationRingDominates : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x y : S) (O : Subalgebra k K), (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) → Dominates O (M.stalkSubalgebra x) → Dominates O (M.stalkSubalgebra y) → x = y
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
