import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PresentationChains.LogBlowupProperties
open scoped BigOperators
namespace Desingularization.LogResolution.Patching.ResolutionConditions
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

def ModelBoundsIdealAt (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (I J : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  ∃ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I, w.HasCenter R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
    ∀ f ∈ Desingularization.LogRegularModels.pullback F.X J R, gaussNorm w (τ f) ≤ Desingularization.LogRegularModels.idealNorm F.X J w
def PointwiseEquiv (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (I I' : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop := ModelBoundsIdealAt F I I' w ∧ ModelBoundsIdealAt F I' I w
def IsEventuallyOnLink (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (P : Desingularization.LogRegularModels.SeminormPoint k K → Prop) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop :=
  ∃ N, @IsOpen _ F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N ∩ F.link, P w'
def goodLocus (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (I : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.Model k K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I | IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R}
def IsUniformizerPrincipal (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) : Prop := ∀ R ∈ F.X, IsPrincipalAt F.π R
def HasRatioRegionExtension (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X) : Prop := ∀ (J a b I₀ : Desingularization.LogRegularModels.IdealSheaf k K) (x' x : ℝ),
  c.IsStable F.X J → c.IsStable F.X a → c.IsStable F.X b → c.IsStable F.X I₀ → 0 < x' → x' < x →
  (∀ w ∈ F.link, Desingularization.LogRegularModels.idealNorm F.X a w ≤ x * Desingularization.LogRegularModels.idealNorm F.X b w →
    IsEventuallyOnLink F (fun w' => ModelBoundsIdealAt F I₀ J w' ∧ ModelBoundsIdealAt F I₀ a w' ∧ ModelBoundsIdealAt F I₀ b w') w) →
  ∃ I, c.IsStable F.X I ∧ (∀ w ∈ F.link, ModelBoundsIdealAt F I J w) ∧
    ∀ w ∈ F.link, Desingularization.LogRegularModels.idealNorm F.X a w ≤ x' * Desingularization.LogRegularModels.idealNorm F.X b w → IsEventuallyOnLink F (PointwiseEquiv F I I₀) w
variable (k)
def HasPointwiseGluing : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (c : PresentationChain F F.X)
  (a b I₁ I₂ : Desingularization.LogRegularModels.IdealSheaf k K) (x y : ℝ), IsUniformizerPrincipal F → c.IsStable F.X a → c.IsStable F.X b → c.IsStable F.X I₁ → c.IsStable F.X I₂ →
  0 < x → x < y → ∃ I, c.IsStable F.X I ∧ ∀ w ∈ F.link,
    let lo := Desingularization.LogRegularModels.idealNorm F.X a w ≤ y * Desingularization.LogRegularModels.idealNorm F.X b w
    let hi := x * Desingularization.LogRegularModels.idealNorm F.X b w ≤ Desingularization.LogRegularModels.idealNorm F.X a w
    (lo → ModelBoundsIdealAt F I₁ a w ∧ ModelBoundsIdealAt F I₁ b w) → (hi → ModelBoundsIdealAt F I₂ a w ∧ ModelBoundsIdealAt F I₂ b w) → (lo → hi → PointwiseEquiv F I₁ I₂ w) →
    (lo → PointwiseEquiv F I I₁ w) ∧ (hi → PointwiseEquiv F I I₂ w)
end Desingularization.LogResolution.Patching.ResolutionConditions
