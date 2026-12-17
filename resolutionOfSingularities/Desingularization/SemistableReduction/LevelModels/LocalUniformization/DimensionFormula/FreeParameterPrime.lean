import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def FreeParameterPrime : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (R : Subalgebra vk.integer K),
  IsPoint R → ∀ (C : LogCoordinates R (π R)) (i : Fin C.c), ∀ f ∈ R, ∀ g ∈ R,
    f * g / C.y i ∈ R → f / C.y i ∈ R ∨ g / C.y i ∈ R
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
