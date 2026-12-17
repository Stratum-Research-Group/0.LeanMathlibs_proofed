import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def CodimLEStableUnderBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V,
  ∀ J m, c.IsStableIdeal V J → c.HasCodimLE V w m → c.HasCodimLE (normalizedBlowup V J) w m

def UnitMemOfCodimZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V,
  ∀ z ∈ V, w.HasCenterOn z → IsLogRegular (pullback F.X F.π) z → c.HasCodimLE V w 0 → ∀ I MI, c.IsStableIdeal V I →
    IsTaylorCoeffIdeal (pullback F.X F.π) I MI z → (1 : K) ∈ MI z → (1 : K) ∈ I z

def CodimZeroOfUnitRadius : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V
    (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V,
  ∀ z ∈ V, w.HasCenterOn z → (∃ m ∈ c.M, ∃ p ∈ m.presentationsAt z, IsUnitIn z p.T) → c.HasCodimLE V w 0 ∧
    ∀ I, c.IsStableIdeal V I → IsMonomialIdeal (pullback F.X F.π) (fun R => integralClosureIdeal R (I R)) z

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
