import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.LogBlowupsAndTaylorIdeals
open scoped BigOperators
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

def _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.ExistsIdealSeeingOnRegion (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X) : Prop := ∀ (J a b I₀ : Desingularization.LogRegularModels.IdealSheaf k K) (x' x : ℝ),
  c.IsStable F.X J → c.IsStable F.X a → c.IsStable F.X b → c.IsStable F.X I₀ → 0 < x' → x' < x →
  (∀ w ∈ F.link, Desingularization.LogRegularModels.idealNorm F.X a w ≤ x * Desingularization.LogRegularModels.idealNorm F.X b w →
    HasNeighborhoodOnLink F (fun w' => ModelBoundsTaylorNorm F I₀ J w' ∧ ModelBoundsTaylorNorm F I₀ a w' ∧ ModelBoundsTaylorNorm F I₀ b w') w) →
  ∃ I, c.IsStable F.X I ∧ (∀ w ∈ F.link, ModelBoundsTaylorNorm F I J w) ∧
    ∀ w ∈ F.link, Desingularization.LogRegularModels.idealNorm F.X a w ≤ x' * Desingularization.LogRegularModels.idealNorm F.X b w → HasNeighborhoodOnLink F (BoundsMutually F I I₀) w
variable (k)
def _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.GlueIdealsAcrossOverlap : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F F.X)
  (a b I₁ I₂ : Desingularization.LogRegularModels.IdealSheaf k K) (x y : ℝ), IsPrincipalUniformizer F → c.IsStable F.X a → c.IsStable F.X b → c.IsStable F.X I₁ → c.IsStable F.X I₂ →
  0 < x → x < y → ∃ I, c.IsStable F.X I ∧ ∀ w ∈ F.link,
    let lo := Desingularization.LogRegularModels.idealNorm F.X a w ≤ y * Desingularization.LogRegularModels.idealNorm F.X b w
    let hi := x * Desingularization.LogRegularModels.idealNorm F.X b w ≤ Desingularization.LogRegularModels.idealNorm F.X a w
    (lo → ModelBoundsTaylorNorm F I₁ a w ∧ ModelBoundsTaylorNorm F I₁ b w) → (hi → ModelBoundsTaylorNorm F I₂ a w ∧ ModelBoundsTaylorNorm F I₂ b w) → (lo → hi → BoundsMutually F I₁ I₂ w) →
    (lo → BoundsMutually F I I₁ w) ∧ (hi → BoundsMutually F I I₂ w)
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
