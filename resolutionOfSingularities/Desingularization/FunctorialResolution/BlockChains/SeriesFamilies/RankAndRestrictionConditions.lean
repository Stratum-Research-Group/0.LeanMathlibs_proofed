import Desingularization.SemistableReduction.SeriesFamilies.RankAndRestrictionConditions
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
end
variable (k : Type u) [Field k]
def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.MaximalIdealMonomialOfCodZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V),
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V,
  w.HasCenter z → η.HasCenter ξ → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEAt c z 0 →
  Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) ξ ∩ Desingularization.LogRegularModels.nonUnits ξ)
def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.RestrictionWordsReduce : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K), _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ →
  ∀ z' ∈ F'.X, ∀ z, SingularLocusIdeals.LiesOverPoint A.space ρ z' z → ∀ l, A.c.IsPresentationWordAt z l →
  ∃ l', c'.IsPresentationWordAt z' l' ∧ ∃ e : (composeList l).σ ≃ (composeList l').σ, ∀ f : ξ, ∀ d,
    ∃ h : coeff d ((composeList l).τ f) ∈ ξ, coeff (Finsupp.equivMapDomain e d) ((composeList l').τ (ρ f)) = ρ ⟨_, h⟩
end Desingularization.SemistableReduction.BallFamilies
