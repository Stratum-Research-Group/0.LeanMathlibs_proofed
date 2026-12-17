import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.CompatibleModels
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def ModelPointIsLocal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), M.stalkSubalgebra x ∈ spec (M.stalkSubalgebra x)

def ModelPointDominatedUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (O : Subalgebra k K) (x y : S), O ∈ spec O → Dominates O (M.stalkSubalgebra x) → Dominates O (M.stalkSubalgebra y) → x = y

def NotMemSupportOfOneMemIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData) (x : S), (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x) → x ∉ I.support
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
