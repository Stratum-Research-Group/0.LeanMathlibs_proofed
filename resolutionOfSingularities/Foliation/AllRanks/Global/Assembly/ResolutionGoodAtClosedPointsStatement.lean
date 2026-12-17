import Mathlib
import Foliation.Statement.AnyRankReduction

open AlgebraicGeometry CategoryTheory Foliation.Statement

universe u

namespace Foliation.AllRanks.Global.Assembly

def GoodAtClosedPointsImpliesGoodOffZ : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f] [Smooth f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
  ∀ (Z : Set X), IsClosed Z → (∀ x : X, IsClosed ({x} : Set X) → x ∉ Z → IsFreeStronglyGoodStalk f F x) →
    ∀ x : X, x ∉ Z → IsFreeStronglyGoodStalk f F x

def FoliationReductionAnyRankGoodAtClosedPoints : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X]
    [IsProper f] [Smooth f],
  letI := functionFieldAlgebra f
  ∀ F : Submodule X.functionField (Derivation k X.functionField X.functionField), (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) →
  ∀ (Z : Set X) (hZ : IsClosed Z), Z ≠ Set.univ →
    (∀ x : X, IsClosed ({x} : Set X) → x ∉ Z → IsFreeStronglyGoodStalk f F x) →
    HasReductionOver f F Z hZ

end Foliation.AllRanks.Global.Assembly
