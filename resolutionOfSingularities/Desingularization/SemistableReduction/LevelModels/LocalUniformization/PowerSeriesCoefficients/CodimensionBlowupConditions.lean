import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CodimLEStableUnderBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V,
  ∀ J m, c.IsStableIdeal V J → c.CodimLE V w m → c.CodimLE (normalizedBlowup V J) w m

def OneMemOfCodimZeroMonomialIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V,
  ∀ z ∈ V, w.HasCenter z → HasLogCoordinates (pullback F.X F.π) z → c.CodimLE V w 0 → ∀ I MI, c.IsStableIdeal V I →
    IsLogDerivativeClosure (pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z

def CodimZeroOfUnitRadius : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V
    (c : PresentationChain F V), F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V,
  ∀ z ∈ V, w.HasCenter z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, IsUnitIn z p.T) → c.CodimLE V w 0 ∧
    ∀ I, c.IsStableIdeal V I → IsMonomialIdeal (pullback F.X F.π) (fun R => integralClosureIdeal R (I R)) z
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
