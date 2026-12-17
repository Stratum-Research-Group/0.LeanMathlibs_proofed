import Desingularization.SemistableReduction.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
noncomputable def constantPartInAddedVars {σ β : Type} (F : MvPowerSeries (σ ⊕ β) K) : MvPowerSeries (σ ⊕ β) K :=
  fun d => by classical exact if ∀ b, d (Sum.inr b) = 0 then coeff d F else 0
end
variable (k : Type u) [Field k]
def MaximalIdealMonomialOfCodZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) W V (c : PresentationChain F V),
  F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V,
  w.HasCenter z → η.HasCenter ξ → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) ξ → CodimLEAt c z 0 →
  Desingularization.LogRegularModels.nonUnits ξ = Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) ξ ∩ Desingularization.LogRegularModels.nonUnits ξ)
def RestrictionWordsReduce : Prop := ∀ (A : Cubes.LocalizedFrame k) (K' : Type u) [Field K'] [Algebra k K'] (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : Desingularization.LogRegularModels.IdealSheaf k A.K), SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ φ →
  ∀ z' ∈ F'.X, ∀ z, SingularLocusIdeals.LiesOverPoint A.space ρ z' z → ∀ l, A.c.IsPresentationWordAt z l →
  ∃ l', c'.IsPresentationWordAt z' l' ∧ ∃ e : (composeList l).σ ≃ (composeList l').σ, ∀ f : ξ, ∀ d,
    ∃ h : coeff d ((composeList l).τ f) ∈ ξ, coeff (Finsupp.equivMapDomain e d) ((composeList l').τ (ρ f)) = ρ ⟨_, h⟩
def RankInAppendTranscendental : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ β : Type} (z : Subalgebra k K), BirationalAlgebra.IsLocalSubalgebra z →
  ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (F₀ G₀ : MvPowerSeries (σ ⊕ β) K), RatiosAlgIndependentAt z F G →
  HasCoeffsIn z F₀ → HasCoeffsIn z G₀ → HasUnitCoeff z (constantPartInAddedVars G₀) → HasUnitCoeff z (F₀ * constantPartInAddedVars G₀ - G₀ * constantPartInAddedVars F₀) →
  RatiosAlgIndependentAt z (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀))
    (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀))
end Desingularization.SemistableReduction.BallFamilies
