import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TermBelow
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}
variable (D : HomogeneousLogCoordinates i μ M g R')

def maximalIdealGenerators : Set K :=
  {f | ∃ x : k × D.wt.ker, (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c ∧ (x.1⁻¹, -(x.2 : ExponentLattice D.r D.c)) ∉ extendedExponentMonoid D.vertexMonoid D.c ∧
    f = term (characterBelow D) x}

theorem maximalIdealGenerators_subset_nonunitsIn : maximalIdealGenerators D ⊆ nonunitsIn (R'.comap (i.restrictScalars vk.integer)) := by
  rintro t ⟨x, hx, h0, rfl⟩
  exact ⟨term_characterBelow_mem_comap D x hx, not_isUnitIn_term_characterBelow D x hx h0⟩

theorem maximalIdealGenerators_subset_monomialSubalgebra : maximalIdealGenerators D ⊆ monomialSubalgebra vk (characterBelow D) {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W := by
  rintro t ⟨x, hx, -, rfl⟩
  exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
