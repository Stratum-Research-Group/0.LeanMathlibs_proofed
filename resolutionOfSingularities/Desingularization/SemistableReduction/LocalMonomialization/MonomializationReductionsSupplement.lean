import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalMonomialization.LocalMonomializationProperties
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductions
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (p : ℕ)

def TerminalOfLocalUniformization : Prop := ∀ n, EmbeddedLocalUniformization k n → _root_.Desingularization.SemistableReduction.LocalMonomialization.TerminalPointsExist k Ω w n

end Desingularization.SemistableReduction.LocalMonomialization

