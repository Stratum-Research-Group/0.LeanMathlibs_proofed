import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
open AlgebraicGeometry CategoryTheory
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable (k : Type u) [CommRing k]

def ValuationRingDominatesUniquePoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x y : S) (O : Subalgebra k K), (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) → Dominates O (M.point x) → Dominates O (M.point y) → x = y

def PointIsLocal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), M.point x ∈ spec (M.point x)

def DominatesUniquePoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (O : Subalgebra k K) (x y : S), O ∈ spec O → Dominates O (M.point x) → Dominates O (M.point y) → x = y

def NotMemSupportOfOneMemIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (I : S.IdealSheafData) (x : S), (1 : K) ∈ M.idealOfSheaf I (M.point x) → x ∉ I.support
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves
