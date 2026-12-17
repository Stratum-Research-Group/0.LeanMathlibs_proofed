import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FiniteNormalization
def NormalizationIsFG {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (K : Type u) [Field K] [Algebra k K] : Prop :=
  ∀ (A : Subalgebra vk.integer K), A.FG → Desingularization.SemistableReduction.LevelSubrings.FractionFieldEq A →
    (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A).FG
end Desingularization.SemistableReduction.FiniteNormalization
