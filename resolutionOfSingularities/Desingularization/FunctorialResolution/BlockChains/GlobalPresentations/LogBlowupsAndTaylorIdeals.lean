import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StablePresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallPresentations
universe u
variable (k : Type u) [Field k]

section
variable {k} {K : Type u} [Field K] [Algebra k K]
end

def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  (∀ J, c.IsStable V J → c.IsStable V (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (J R)) ∧
    ∀ m ∈ c.M, m.IsStrictlyStable V (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (J R))) ∧
  (∀ V' J, Desingularization.LogRegularModels.IsOpenSubspace V' V → V'.Nonempty → F.G.IsCoveredByInvariantCharts V' → F.IsAdmissibleIdeal V' J →
    (∀ m ∈ c.M, m.IsStrictlyStable V' J) → ∀ m ∈ c.M, m.IsStrictlyStable V (Desingularization.LogRegularModels.extendByClosure V' J)) ∧
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal V J → Desingularization.LogRegularModels.IsCosupportedIn V J (Desingularization.LogRegularModels.pullback F.X F.π) → ∃ Jst, c.IsStable V Jst ∧ (∀ R ∈ V, J R ⊆ Jst R) ∧
    ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → Desingularization.LogRegularModels.idealNorm V Jst w = Desingularization.LogRegularModels.idealNorm V J η) ∧
  (∀ J, F.IsAdmissibleIdeal V J → (c.IsStable V J ↔ ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → Desingularization.LogRegularModels.idealNorm V J w = Desingularization.LogRegularModels.idealNorm V J η))
def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.ChainLiftsToBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) J, F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → c.IsStable V J →
  ∃ c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F (Desingularization.LogRegularModels.normalizedBlowup V J), c'.tor = c.tor ∧
    List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily (Desingularization.LogRegularModels.normalizedBlowup V J)) =>
      ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup V J, m'.presentationsAt R ⊆ m.presentationsAt R) c.M c'.M
def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V,
  (∃! η, c.IsGaussPoint w η) ∧ ∀ η, c.IsGaussPoint w η → η ∈ F.tube V ∧ Desingularization.LogRegularModels.idealNorm F.X F.π η = Desingularization.LogRegularModels.idealNorm F.X F.π w ∧
    ∀ ξ ∈ V, η.HasCenter ξ → ∀ p, (p = c.tor ∨ ∃ m ∈ c.M, p ∈ m.presentationsAt ξ) → ∀ f ∈ ξ, gaussNorm η (p.τ f) = η.v f
def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointSeparation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V →
  ∀ w ∈ F.link ∩ F.tube V, ∀ η, c.IsGaussPoint w η →
    (∀ w' ∈ F.link ∩ F.tube V, c.IsGaussPoint w' η ↔ ∀ J, c.IsStable V J → Desingularization.LogRegularModels.idealNorm V J w' = Desingularization.LogRegularModels.idealNorm V J w) ∧
    ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ → z ≤ ξ ∧
      (Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z) ∧ (Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) z)
def _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.CodimLEBlowupAndUnitIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V,
  (∀ J m, c.IsStable V J → c.CodimLE V w m → c.CodimLE (Desingularization.LogRegularModels.normalizedBlowup V J) w m) ∧
  (∀ z ∈ V, w.HasCenter z → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z → c.CodimLE V w 0 → ∀ I MI, c.IsStable V I →
    IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z) ∧
  (∀ z ∈ V, w.HasCenter z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, Desingularization.LogRegularModels.IsUnitIn z p.T) → c.CodimLE V w 0 ∧
    ∀ I, c.IsStable V I → Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (I R)) z)
end Desingularization.SemistableReduction.BallPresentations
