import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

variable (vk) in
def ContractionFinitelyGenerated : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {z ξ : Subalgebra vk.integer K}, IsPoint z → ξ ∈ spec z →
  ∀ S : Set K, S.Finite → S ⊆ ξ → (∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ span ξ S) →
  ∃ T : Set K, T.Finite ∧ {f | f ∈ z ∧ f ∈ span ξ S} = span z T

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
