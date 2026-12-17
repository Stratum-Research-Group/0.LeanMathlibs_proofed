import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
open scoped BigOperators
namespace Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

def ModelBoundsTaylorNorm (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (I J : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  ∃ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I, w.HasCenter R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
    ∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R, gaussNorm w (τ f) ≤ Desingularization.LogRegularModels.idealNorm F.X J w
def BoundsMutually (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (I I' : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop := ModelBoundsTaylorNorm F I I' w ∧ ModelBoundsTaylorNorm F I' I w
def HasNeighborhoodOnLink (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (P : Desingularization.LogRegularModels.SeminormPoint k K → Prop) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  ∃ N, @IsOpen _ F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N ∩ F.link, P w'
def goodLocus (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (I : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.Model k K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R}
def IsPrincipalUniformizer (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Prop := ∀ R ∈ F.X, IsPrincipalAt F.π R
def ExistsIdealSeeingOnRegion (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X) : Prop := ∀ (J a b I₀ : Desingularization.LogRegularModels.IdealSheaf k K) (x' x : ℝ),
  c.IsStable F.X J → c.IsStable F.X a → c.IsStable F.X b → c.IsStable F.X I₀ → 0 < x' → x' < x →
  (∀ w ∈ F.link, Desingularization.LogRegularModels.idealNorm F.X a w ≤ x * Desingularization.LogRegularModels.idealNorm F.X b w →
    HasNeighborhoodOnLink F (fun w' => ModelBoundsTaylorNorm F I₀ J w' ∧ ModelBoundsTaylorNorm F I₀ a w' ∧ ModelBoundsTaylorNorm F I₀ b w') w) →
  ∃ I, c.IsStable F.X I ∧ (∀ w ∈ F.link, ModelBoundsTaylorNorm F I J w) ∧
    ∀ w ∈ F.link, Desingularization.LogRegularModels.idealNorm F.X a w ≤ x' * Desingularization.LogRegularModels.idealNorm F.X b w → HasNeighborhoodOnLink F (BoundsMutually F I I₀) w
variable (k)
def GlueIdealsAcrossOverlap : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X)
  (a b I₁ I₂ : Desingularization.LogRegularModels.IdealSheaf k K) (x y : ℝ), IsPrincipalUniformizer F → c.IsStable F.X a → c.IsStable F.X b → c.IsStable F.X I₁ → c.IsStable F.X I₂ →
  0 < x → x < y → ∃ I, c.IsStable F.X I ∧ ∀ w ∈ F.link,
    let lo := Desingularization.LogRegularModels.idealNorm F.X a w ≤ y * Desingularization.LogRegularModels.idealNorm F.X b w
    let hi := x * Desingularization.LogRegularModels.idealNorm F.X b w ≤ Desingularization.LogRegularModels.idealNorm F.X a w
    (lo → ModelBoundsTaylorNorm F I₁ a w ∧ ModelBoundsTaylorNorm F I₁ b w) → (hi → ModelBoundsTaylorNorm F I₂ a w ∧ ModelBoundsTaylorNorm F I₂ b w) → (lo → hi → BoundsMutually F I₁ I₂ w) →
    (lo → BoundsMutually F I I₁ w) ∧ (hi → BoundsMutually F I I₂ w)
end Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
