import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

def ModelBoundsIdealAt (F : EquivariantVarietyWithBoundary vk K j) (I J : IdealSheaf vk K) (w : SeminormPoint vk K) : Prop :=
  ∃ R ∈ normalizedBlowup F.X I, w.HasCenter R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
    ∀ f ∈ pullback F.X J R, gaussNorm w (τ f) ≤ idealNorm F.X J w
def PointwiseEquivalent (F : EquivariantVarietyWithBoundary vk K j) (I I' : IdealSheaf vk K) (w : SeminormPoint vk K) : Prop := ModelBoundsIdealAt F I I' w ∧ ModelBoundsIdealAt F I' I w
def HasNormalizedTubeNeighborhood (F : EquivariantVarietyWithBoundary vk K j) (P : SeminormPoint vk K → Prop) (w : SeminormPoint vk K) : Prop :=
  ∃ N, @IsOpen _ F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N ∩ F.normalizedTube, P w'
def logCoordinateLocus (F : EquivariantVarietyWithBoundary vk K j) (I : IdealSheaf vk K) : ModelSpace vk K := {R ∈ normalizedBlowup F.X I | HasLogCoordinates (pullback F.X F.π) R}
def BoundaryIdealIsPrincipal (F : EquivariantVarietyWithBoundary vk K j) : Prop := ∀ R ∈ F.X, IsPrincipalAt F.π R
def ExtendsEquivalenceOnSector (F : EquivariantVarietyWithBoundary vk K j) (c : PresentationChain F F.X) : Prop := ∀ (J a b I₀ : IdealSheaf vk K) (x' x : ℝ),
  c.IsStableIdeal F.X J → c.IsStableIdeal F.X a → c.IsStableIdeal F.X b → c.IsStableIdeal F.X I₀ → 0 < x' → x' < x →
  (∀ w ∈ F.normalizedTube, idealNorm F.X a w ≤ x * idealNorm F.X b w →
    HasNormalizedTubeNeighborhood F (fun w' => ModelBoundsIdealAt F I₀ J w' ∧ ModelBoundsIdealAt F I₀ a w' ∧ ModelBoundsIdealAt F I₀ b w') w) →
  ∃ I, c.IsStableIdeal F.X I ∧ (∀ w ∈ F.normalizedTube, ModelBoundsIdealAt F I J w) ∧
    ∀ w ∈ F.normalizedTube, idealNorm F.X a w ≤ x' * idealNorm F.X b w → HasNormalizedTubeNeighborhood F (PointwiseEquivalent F I I₀) w
variable (vk)
def PointwiseGluing : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (c : PresentationChain F F.X)
  (a b I₁ I₂ : IdealSheaf vk K) (x y : ℝ), BoundaryIdealIsPrincipal F → c.IsStableIdeal F.X a → c.IsStableIdeal F.X b → c.IsStableIdeal F.X I₁ → c.IsStableIdeal F.X I₂ →
  0 < x → x < y → ∃ I, c.IsStableIdeal F.X I ∧ ∀ w ∈ F.normalizedTube,
    let lo := idealNorm F.X a w ≤ y * idealNorm F.X b w
    let hi := x * idealNorm F.X b w ≤ idealNorm F.X a w
    (lo → ModelBoundsIdealAt F I₁ a w ∧ ModelBoundsIdealAt F I₁ b w) → (hi → ModelBoundsIdealAt F I₂ a w ∧ ModelBoundsIdealAt F I₂ b w) → (lo → hi → PointwiseEquivalent F I₁ I₂ w) →
    (lo → PointwiseEquivalent F I I₁ w) ∧ (hi → PointwiseEquivalent F I I₂ w)
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
