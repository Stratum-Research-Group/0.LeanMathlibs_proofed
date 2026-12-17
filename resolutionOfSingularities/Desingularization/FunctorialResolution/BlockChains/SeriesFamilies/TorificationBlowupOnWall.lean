import Desingularization.SemistableReduction.SeriesFamilies.TorificationBlowupOnWall
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.MuGradingWall
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]
def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TorificationBlowupPreservesGoodOnWall : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.wall A B i μ M a b Ξ, Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R' →
  ∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup {R'} (torificIdeal i μ M), Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal R'' ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal (R''.comap i)
end Desingularization.SemistableReduction.BallFamilies
