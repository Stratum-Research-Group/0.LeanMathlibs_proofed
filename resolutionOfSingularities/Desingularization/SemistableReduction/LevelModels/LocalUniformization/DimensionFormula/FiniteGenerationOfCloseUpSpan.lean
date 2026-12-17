import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k]

def CloseUpSpanFG (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {V : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety V → IsCoherentIdealSheaf V J →
    ∀ {A : Subalgebra vk.integer K}, IsAffineChart A → ∃ T' : Set K, T'.Finite ∧ span A T' = span A (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J A)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
