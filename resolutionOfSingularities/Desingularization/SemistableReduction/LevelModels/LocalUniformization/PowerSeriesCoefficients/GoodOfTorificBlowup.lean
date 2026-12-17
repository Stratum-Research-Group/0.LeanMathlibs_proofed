import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
def GoodOfTorificBlowupOnWall : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → B.IsStableIdeal Ξ → ∀ R' ∈ wall A B i μ M a b Ξ, HasLogCoordinates B.boundaryIdeal R' →
  ∀ R'' ∈ normalizedBlowup {R'} (torificIdeal i μ M), HasLogCoordinates B.boundaryIdeal R'' ∧ HasLogCoordinates A.boundaryIdeal (R''.comap (i.restrictScalars vk.integer))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
