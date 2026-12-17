import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

def CodimLEBlowupOfStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V,
  ∀ J m, c.IsStable V J → c.CodimLE V w m → c.CodimLE (Desingularization.LogRegularModels.normalizedBlowup V J) w m

def OneMemOfOneMemMonomialPart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V,
  ∀ z ∈ V, w.HasCenter z → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) z → c.CodimLE V w 0 → ∀ I MI, c.IsStable V I →
    IsTaylorCoeffIdeal (Desingularization.LogRegularModels.pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z

def CodimZeroOfUnitRadius : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V,
  ∀ z ∈ V, w.HasCenter z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, Desingularization.LogRegularModels.IsUnitIn z p.T) → c.CodimLE V w 0 ∧
    ∀ I, c.IsStable V I → Desingularization.LogRegularModels.IsMonomialIdeal (Desingularization.LogRegularModels.pullback F.X F.π) (fun R => Desingularization.LogRegularModels.integralClosureIdeal R (I R)) z

end Desingularization.SemistableReduction.BallFamilies
