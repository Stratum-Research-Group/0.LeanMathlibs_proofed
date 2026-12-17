import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SplitTorificMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GoodChartOverMonoidAlgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def GoodOfHorizontalPoint : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra vk.integer K') (M : ℕ) (c g : K), InvariantChartSetting i μ E M c g → ∀ R' ∈ spec E, HasLogCoordinates (principalIdeal (i g)) R' →
  (¬ ∃ a : k, a ≠ 0 ∧ vk a < 1 ∧ algebraMap k K' a ∈ nonunitsIn R') →
  HasLogCoordinates (principalIdeal g) (R'.comap (i.restrictScalars vk.integer))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
