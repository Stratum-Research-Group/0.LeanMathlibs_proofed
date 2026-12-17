import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
noncomputable def inrDegreeZeroPart {σ β : Type} (F : MvPowerSeries (σ ⊕ β) K) : MvPowerSeries (σ ⊕ β) K :=
  fun d => by classical exact if ∀ b, d (Sum.inr b) = 0 then coeff d F else 0
end
variable (k : Type u) [Field k]
def MaximalIdealMonomialOfCodimZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : TorusVarietyWithBoundary k K j) W V (c : PresentationChain F V),
  F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V,
  w.HasCenterOn z → η.HasCenterOn ξ → IsLogRegular (pullback F.X F.π) ξ → ¬ c.HasUnitRadiusAt z → RankCodimAt c z 0 →
  nonUnitsIn ξ = spanIn ξ (monomials (pullback F.X F.π) ξ ∩ nonUnitsIn ξ)
def RestrictionWordsExist : Prop := ∀ (A : BallAppending.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k A.K), GaussPointCharts.IsRestrictionToClosure A.F F' A.c c' ρ φ →
  ∀ z' ∈ F'.X, ∀ z, GaussPointCharts.LiesOverInClosure A.space ρ z' z → ∀ l, A.c.IsPresentationWordAt z l →
  ∃ l', c'.IsPresentationWordAt z' l' ∧ ∃ e : (wordExpansion l).σ ≃ (wordExpansion l').σ, ∀ f : ξ, ∀ d,
    ∃ h : coeff d ((wordExpansion l).τ f) ∈ ξ, coeff (Finsupp.equivMapDomain e d) ((wordExpansion l').τ (ρ f)) = ρ ⟨_, h⟩
def RatiosAlgIndependentAppendRatio : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ β : Type} (z : Subalgebra k K), BirationalSubalgebras.IsLocalSubalgebra z →
  ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (F₀ G₀ : MvPowerSeries (σ ⊕ β) K), RatiosAlgIndependent z F G →
  HasCoeffsIn z F₀ → HasCoeffsIn z G₀ → HasUnitCoeff z (inrDegreeZeroPart G₀) → HasUnitCoeff z (F₀ * inrDegreeZeroPart G₀ - G₀ * inrDegreeZeroPart F₀) →
  RatiosAlgIndependent z (Fin.append (fun i => renameVars Sum.inl (F i)) (fun _ : Fin 1 => F₀))
    (Fin.append (fun i => renameVars Sum.inl (G i)) (fun _ : Fin 1 => G₀))
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
