import Desingularization.SemistableReduction.LocalDominatingModels.LogBlowupPoints
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocalDominatingModels
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j)
end
section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
end
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ) : Prop :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i (fun _ : Unit => μ) (fun _ => N)
end Desingularization.SemistableReduction.Cubes
