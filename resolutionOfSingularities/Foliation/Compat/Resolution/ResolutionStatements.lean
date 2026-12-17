import Foliation.Compat.Resolution.PerfectBaseField
import Mathlib
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
open AlgebraicGeometry CategoryTheory IntermediateField
open scoped NNReal
universe u
namespace Foliation.Compat.Resolution
def IsResolutionIsoOver {W X : Scheme.{u}} (π : W ⟶ X) (U : X.Opens) : Prop :=
  AlgebraicGeometry.IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
    (U : Set X).Nonempty ∧ IsIso (π ∣_ U)
def IsProjectiveVariety (k : Type u) [Field k] (X : Scheme.{u}) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ ∃ (N : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)),
    IsClosedImmersion i
def ProjectiveResolutionIsoOverRegularLocus (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ X : Scheme.{u}, IsProjectiveVariety k X → topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), IsResolutionIsoOver π U ∧
      ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)
def SeparatedResolutionIsoOverRegularLocus (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)), AlgebraicGeometry.IsIntegral X → IsSeparated f →
    LocallyOfFiniteType f → QuasiCompact f → topologicalKrullDim X ≤ n →
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), IsResolutionIsoOver π U ∧
      ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x)
section LU
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
variable {k}
end LU
section Charts
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
variable {k}
variable (k)
end Charts
section Core
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
end Core
end Foliation.Compat.Resolution
