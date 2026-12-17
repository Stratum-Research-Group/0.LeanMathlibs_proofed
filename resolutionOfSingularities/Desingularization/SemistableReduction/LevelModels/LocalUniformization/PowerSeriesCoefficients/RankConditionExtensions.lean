import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
noncomputable def degreeZeroPartInr {σ β : Type} (F : MvPowerSeries (σ ⊕ β) K) : MvPowerSeries (σ ⊕ β) K :=
  fun d => by classical exact if ∀ b, d (Sum.inr b) = 0 then coeff d F else 0
end
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def MaximalIdealMonomialOfCodimZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantVarietyWithBoundary vk K j) W V (c : PresentationChain F V),
  F.IsAdmissibleBlowup W → IsOpenSubspace V W → F.G.IsCoveredByHomogeneousCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V,
  w.HasCenter z → η.HasCenter ξ → HasLogCoordinates (pullback F.X F.π) ξ → CodimLEAt c z 0 →
  nonunitsIn ξ = span ξ (monomials (pullback F.X F.π) ξ ∩ nonunitsIn ξ)
def WordsRestrictAlongResidue : Prop := ∀ (A : CubeTowers.LocalizedFrame vk) (K' : Type u) [Field K'] [Algebra k K'] (F' : EquivariantVarietyWithBoundary vk K' A.j) (c' : PresentationChain F' F'.X)
    (ξ : Subalgebra vk.integer A.K) (ρ : ξ →ₐ[vk.integer] K') (φ : IdealSheaf vk A.K), SemistableBlowups.IsClosureRestriction A.F F' A.c c' ρ φ →
  ∀ z' ∈ F'.X, ∀ z, SemistableBlowups.LiesOver A.variety ρ z' z → ∀ l, A.c.IsPresentationWordAt z l →
  ∃ l', c'.IsPresentationWordAt z' l' ∧ ∃ e : (expansionOfList l).σ ≃ (expansionOfList l').σ, ∀ f : ξ, ∀ d,
    ∃ h : coeff d ((expansionOfList l).τ f) ∈ ξ, coeff (Finsupp.equivMapDomain e d) ((expansionOfList l').τ (ρ f)) = ρ ⟨_, h⟩
def RankConditionAppendTranscendental : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {σ β : Type} (z : Subalgebra vk.integer K), CommutativeAlgebra.IsLocalSubalgebra z →
  ∀ {ρ : ℕ} (F G : Fin ρ → MvPowerSeries σ K) (F₀ G₀ : MvPowerSeries (σ ⊕ β) K), ReductionsAlgebraicallyIndependent z F G →
  HasCoeffsIn z F₀ → HasCoeffsIn z G₀ → HasUnitCoeff z (degreeZeroPartInr G₀) → HasUnitCoeff z (F₀ * degreeZeroPartInr G₀ - G₀ * degreeZeroPartInr F₀) →
  ReductionsAlgebraicallyIndependent z (Fin.append (fun i => rename Sum.inl (F i)) (fun _ : Fin 1 => F₀))
    (Fin.append (fun i => rename Sum.inl (G i)) (fun _ : Fin 1 => G₀))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
