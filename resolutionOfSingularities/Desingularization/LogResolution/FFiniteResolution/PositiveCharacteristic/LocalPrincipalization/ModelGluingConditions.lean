import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

def ModelControlsIdealAt (F : TorusVarietyWithBoundary k K j) (I J : IdealSheaf k K) (w : SeminormPoint k K) : Prop :=
  ∃ R ∈ normalizedBlowup F.X I, w.HasCenterOn R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
    ∀ f ∈ pullback F.X J R, gaussNorm w (τ f) ≤ idealNorm F.X J w

def SeeEachOther (F : TorusVarietyWithBoundary k K j) (I I' : IdealSheaf k K) (w : SeminormPoint k K) : Prop := ModelControlsIdealAt F I I' w ∧ ModelControlsIdealAt F I' I w

def IsEventuallyOnNormalizedTube (F : TorusVarietyWithBoundary k K j) (P : SeminormPoint k K → Prop) (w : SeminormPoint k K) : Prop :=
  ∃ N, @IsOpen _ F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N ∩ F.normalizedTube, P w'

def logRegularLocus (F : TorusVarietyWithBoundary k K j) (I : IdealSheaf k K) : BirationalSpace k K := {R ∈ normalizedBlowup F.X I | IsLogRegular (pullback F.X F.π) R}

def BoundaryIdealPrincipal (F : TorusVarietyWithBoundary k K j) : Prop := ∀ R ∈ F.X, IsPrincipalAt F.π R

def ExtendsModelFromRegion (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X) : Prop := ∀ (J a b I₀ : IdealSheaf k K) (x' x : ℝ),
  c.IsStableIdeal F.X J → c.IsStableIdeal F.X a → c.IsStableIdeal F.X b → c.IsStableIdeal F.X I₀ → 0 < x' → x' < x →
  (∀ w ∈ F.normalizedTube, idealNorm F.X a w ≤ x * idealNorm F.X b w →
    IsEventuallyOnNormalizedTube F (fun w' => ModelControlsIdealAt F I₀ J w' ∧ ModelControlsIdealAt F I₀ a w' ∧ ModelControlsIdealAt F I₀ b w') w) →
  ∃ I, c.IsStableIdeal F.X I ∧ (∀ w ∈ F.normalizedTube, ModelControlsIdealAt F I J w) ∧
    ∀ w ∈ F.normalizedTube, idealNorm F.X a w ≤ x' * idealNorm F.X b w → IsEventuallyOnNormalizedTube F (SeeEachOther F I I₀) w

def ExtendsModelFromRegionOn (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X) (S : Set (SeminormPoint k K)) : Prop := ∀ (J a b I₀ : IdealSheaf k K) (x' x : ℝ),
  c.IsStableIdeal F.X J → c.IsStableIdeal F.X a → c.IsStableIdeal F.X b → c.IsStableIdeal F.X I₀ → 0 < x' → x' < x →
  (∀ w ∈ S, idealNorm F.X a w ≤ x * idealNorm F.X b w →
    IsEventuallyOnNormalizedTube F (fun w' => ModelControlsIdealAt F I₀ J w' ∧ ModelControlsIdealAt F I₀ a w' ∧ ModelControlsIdealAt F I₀ b w') w) →
  ∃ I, c.IsStableIdeal F.X I ∧ (∀ w ∈ S, IsEventuallyOnNormalizedTube F (ModelControlsIdealAt F I J) w) ∧
    ∀ w ∈ S, idealNorm F.X a w ≤ x' * idealNorm F.X b w → IsEventuallyOnNormalizedTube F (SeeEachOther F I I₀) w

variable (k)

def ExistsGluedModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X)
  (a b I₁ I₂ : IdealSheaf k K) (x y : ℝ), BoundaryIdealPrincipal F → c.IsStableIdeal F.X a → c.IsStableIdeal F.X b → c.IsStableIdeal F.X I₁ → c.IsStableIdeal F.X I₂ →
  0 < x → x < y → ∃ I, c.IsStableIdeal F.X I ∧ ∀ w ∈ F.normalizedTube,
    let lo := idealNorm F.X a w ≤ y * idealNorm F.X b w
    let hi := x * idealNorm F.X b w ≤ idealNorm F.X a w
    (lo → ModelControlsIdealAt F I₁ a w ∧ ModelControlsIdealAt F I₁ b w) → (hi → ModelControlsIdealAt F I₂ a w ∧ ModelControlsIdealAt F I₂ b w) → (lo → hi → SeeEachOther F I₁ I₂ w) →
    (lo → SeeEachOther F I I₁ w) ∧ (hi → SeeEachOther F I I₂ w)

end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
