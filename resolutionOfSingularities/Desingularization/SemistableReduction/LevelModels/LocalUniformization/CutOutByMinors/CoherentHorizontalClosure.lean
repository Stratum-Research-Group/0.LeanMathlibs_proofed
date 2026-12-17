import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SemistableCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def IsCoherentClosureOfHorizontal : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (W : ModelSpace vk K) (ξ : Subalgebra vk.integer K), IsSeparatedVariety W → ξ ∈ W → ξ ≠ ⊤ →
    (∃ c : k, ((vk c : NNReal) : ℝ) = Real.exp (-1) ∧ IsUnitIn ξ (algebraMap k K c)) → IsCoherentIdealSheaf W (closureIdeal ξ)
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
