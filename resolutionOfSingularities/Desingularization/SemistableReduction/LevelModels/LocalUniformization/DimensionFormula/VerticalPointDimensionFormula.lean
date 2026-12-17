import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition

namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def DimensionFormulaVerticalPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (R : Subalgebra vk.integer K) [IsLocalRing R] (n : ℕ),
  IsPoint R → Algebra.trdeg k K = n → (∃ c : k, c ≠ 0 ∧ algebraMap k K c ∈ nonunitsIn R) →
  ∃ (h d : ℕ) (W : Fin d → K), IsResidueTranscendenceBasis R W ∧ h + d = n ∧
    ringKrullDim (R ⧸ Ideal.span {x : R | ∃ c : k, vk c < 1 ∧ (x : K) = algebraMap k K c}) = h

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
