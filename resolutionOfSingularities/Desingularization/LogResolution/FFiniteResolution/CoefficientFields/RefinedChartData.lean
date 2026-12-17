import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ToricRefinementOfChain
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def namedStepPairs (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (β β' βb : Ω) : Set (Ω × Ω) :=
  stepPairsFull p w σ rc β β' βb \
    {pr | (rc.kind = 2 ∧ rc.wlog = false ∧ pr = (((rc.wc : rc.Sp.ambientSubring) : Ω), 1)) ∨
      (rc.kind = 1 ∧ rc.fold = true ∧ rc.w1log = false ∧ pr = (rc.w1, 1))}

theorem monomialStepPairs_subset_stepPairs (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (β β' βb : Ω) :
    namedStepPairs p w σ rc β β' βb ⊆ stepPairsFull p w σ rc β β' βb :=
  Set.sdiff_subset

end

def NamedStepPairsMonomial : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (β' βb : Ω),
      RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) β' →
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (backwardMonomial σ rc β') ∧
      ∀ pr ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb,
        (pr.1 = 0 ∨ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) pr.1) ∧
        (pr.2 = 0 ∨ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) pr.2)

def BackwardMonomialOkOfNamedPairs : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (β' βb : Ω),
      RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState → IsMonomialFactorOfU d σ'.toUniformizationState β' →
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (backwardMonomial σ rc β') →
      QuotientsOfPairsIntegral d (stepPairsFull p w σ rc (backwardMonomial σ rc β') β' βb) → IsMonomialFactorOfU d σ.toUniformizationState (backwardMonomial σ rc β')

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
