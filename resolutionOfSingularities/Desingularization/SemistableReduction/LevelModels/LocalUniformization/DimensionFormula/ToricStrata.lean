import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomainAndTubeDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Mathlib
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def IsStratum (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Prop := HasLogCoordinates π R ∧ nonunitsIn R ⊆ radical R (nonunitsIn R ∩ monomials π R)

def IsBoundaryComponent (π : IdealSheaf vk K) (ξ : Subalgebra vk.integer K) : Prop :=
  IsStratum π ξ ∧ ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ ∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)

noncomputable def ord (π : IdealSheaf vk K) (ξ : Subalgebra vk.integer K) (x : K) : ℤ := by
  classical
  exact if h : ∃ n : ℤ, ∃ g ∈ monomials π ξ, ¬ IsUnitIn ξ g ∧ (∀ m ∈ monomials π ξ, ∃ n : ℕ, IsUnitIn ξ (m / g ^ n)) ∧
      IsUnitIn ξ (x / g ^ n) then h.choose else 0

def componentsThrough (V : ModelSpace vk K) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) : Set (Subalgebra vk.integer K) :=
  {ξ | ξ ∈ V ∧ R ≤ ξ ∧ IsBoundaryComponent π ξ}

noncomputable def tropicalization (V : ModelSpace vk K) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) (m : K) : componentsThrough V π R → ℤ := fun ξ => ord π ξ.1 m

def monomialLattice (V : ModelSpace vk K) (π : IdealSheaf vk K) (R : Subalgebra vk.integer K) : AddSubgroup (componentsThrough V π R → ℤ) :=
  AddSubgroup.closure (tropicalization V π R '' monomials π R)

def IsGoodModel (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K) : Prop :=
  IsSeparatedVariety X ∧ IsCoherentIdealSheaf X π₀ ∧ IsSeparatedVariety V ∧ IsOver V X ∧ ∀ R ∈ V, HasLogCoordinates (pullback X π₀) R

def strata (V : ModelSpace vk K) (π : IdealSheaf vk K) : Set (Subalgebra vk.integer K) := {R | R ∈ V ∧ IsStratum π R}
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def FaceRadicalPrime : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K), IsPoint R →
  ∀ (C : LogCoordinates R (π R)) (F : Set (k × (Fin C.r → ℤ))), F ⊆ C.monoid → ((1 : k), (0 : Fin C.r → ℤ)) ∈ F →
  (∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F) → (∀ a ∈ C.monoid, ∀ b ∈ C.monoid, (a.1 * b.1, a.2 + b.2) ∈ F → a ∈ F) →
  ∃ η ∈ spec R, ∀ R' ∈ spec R, ((∀ a ∈ C.monoid, a.1 ≠ 0 → a ∉ F → ¬ IsUnitIn R' (monomialTerm C.e a)) ↔ R' ≤ η)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
