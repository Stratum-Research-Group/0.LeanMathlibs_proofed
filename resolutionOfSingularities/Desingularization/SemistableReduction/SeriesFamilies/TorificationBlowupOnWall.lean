import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def TorificationBlowupPreservesGoodOnWall : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ wall A B i μ M a b Ξ, Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R' →
  ∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup {R'} (torificIdeal i μ M), Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R'' ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal (R''.comap i)
end Desingularization.SemistableReduction.BallFamilies
