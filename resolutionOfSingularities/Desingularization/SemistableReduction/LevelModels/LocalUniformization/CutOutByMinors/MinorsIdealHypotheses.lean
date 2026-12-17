import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedFrames
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
def MinorsIdealStable : Prop := ∀ (A : LocalizedFrame vk) (K' : Type u) [Field K'] [Algebra k K'] (F' : EquivariantVarietyWithBoundary vk K' A.j) (c' : PresentationChain F' F'.X)
  (ξ : Subalgebra vk.integer A.K) (ρ : ξ →ₐ[vk.integer] K') (φ : IdealSheaf vk A.K) (c : ℕ) (y : Fin c → A.K), IsClosureRestriction A.F F' A.c c' ρ φ → IsCoherentIdealSheaf A.variety φ →
  IsStrictlyStable A.c (closureIdeal ξ) → IsMinimalGeneratingSystem ξ y → (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ φ R → ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
  c'.IsStableIdeal F'.X (minorsIdeal A.variety ρ y) ∧ ∀ O, GlobalPrincipalization.IsAffineChart O → spec O ⊆ A.variety → O ≤ ξ →
    IsGeneratedOn (GlobalPrincipalization.normalization (residueImage ρ O)) (minorsIdeal A.variety ρ y) (mulInvSpan (GlobalPrincipalization.normalization (residueImage ρ O)) (conormalMinors ρ y (closureIdeal ξ O)))
def RestrictedFrameTypeDropsOfCoherent : Prop := ∀ (A : LocalizedFrame vk) (K' : Type u) [Field K'] [Algebra k K'] (F' : EquivariantVarietyWithBoundary vk K' A.j) (c' : PresentationChain F' F'.X)
  (pp : BoundaryIdealIsPrincipal F') (ξ : Subalgebra vk.integer A.K) (ρ : ξ →ₐ[vk.integer] K') (φ : IdealSheaf vk A.K) (r c m s : ℕ), IsClosureRestriction A.F F' A.c c' ρ φ → IsCoherentIdealSheaf A.variety φ →
  (1 : A.K) ∈ φ ξ → (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ φ R → ClosureCutOutByCoordinates A.F.π ξ R r c) → s < r + c → A.CodimLE m → A.ExtendsEquivalenceOnSmallerFrames m s →
  LocalizedFrame.ExtendsEquivalenceOnSector ⟨K', A.j, F', c', pp⟩
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
