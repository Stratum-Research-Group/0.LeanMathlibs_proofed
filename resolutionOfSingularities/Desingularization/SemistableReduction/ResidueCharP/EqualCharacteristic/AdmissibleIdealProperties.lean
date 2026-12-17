import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def FrameSpaceIsModel (K : Type u) [Field K] [Algebra k K] : Prop := ∀ (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j), F.IsAdmissibleBlowup F.X
def PowUniformizerLeIdeal (K : Type u) [Field K] [Algebra k K] : Prop := ∀ (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) J,
  F.IsAdmissibleIdeal F.X J → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ F.X, idealPow F.π M R ⊆ J R
def PullbackIdealQuasiCoherent (K : Type u) [Field K] [Algebra k K] : Prop := ∀ (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V J,
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal V (pullback F.X J)
end Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
