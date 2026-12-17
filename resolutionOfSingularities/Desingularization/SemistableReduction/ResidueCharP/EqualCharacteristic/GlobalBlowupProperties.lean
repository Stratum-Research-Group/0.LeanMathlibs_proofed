import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def NormalizedBlowupIsVariety (K : Type u) [Field K] [Algebra k K] : Prop := ∀ (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) (W : ModelSpace vk K) J,
  IsSeparatedVariety W → F.G.IsCoveredByHomogeneousCharts W → IsCoherentIdealSheaf W J → F.G.IsHomogeneousIdeal W J →
  IsSeparatedVariety (normalizedBlowup W J) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup W J) ∧ (∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W J) R) ∧
  (∀ R ∈ W, (1 : K) ∈ J R → R ∈ normalizedBlowup W J) ∧
  ∀ w : SeminormPoint vk K, (∃ R ∈ W, w.HasCenter R) → (∃ R ∈ W, R = w.R ∧ (1 : K) ∈ J R) → ∃! R', R' ∈ normalizedBlowup W J ∧ w.HasCenter R'

def BlowupOfBlowupIsBlowup (K : Type u) [Field K] [Algebra k K] : Prop := ∀ (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) J J',
  F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal (normalizedBlowup F.X J) J' → ∃ (J'' : IdealSheaf vk K) (d : ℕ), F.IsAdmissibleIdeal F.X J'' ∧
    normalizedBlowup F.X J'' = normalizedBlowup (normalizedBlowup F.X J) J' ∧
    ∀ w ∈ F.tube F.X, idealNorm F.X J'' w = idealNorm F.X J w ^ d * idealNorm (normalizedBlowup F.X J) J' w

def IdealExtendsByClosure (K : Type u) [Field K] [Algebra k K] : Prop := ∀ (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V J,
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → V.Nonempty → F.G.IsCoveredByHomogeneousCharts V → F.IsAdmissibleIdeal V J →
  F.IsAdmissibleIdeal W (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J) ∧ ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom V J R = J R

end Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
