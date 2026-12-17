import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def IsBoundaryPSpanning (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {N : ℕ} (τ : Fin N → Ω) : Prop :=
  (∀ f ∈ adicCompletion w σ.centerSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w σ.centerSubring) ∧
    (∏ i, σ.ch.boundary p w i) ^ (p * K) * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p) ∧
  ∀ i, τ i ∈ adicCompletion w σ.centerSubring

variable {p w}

theorem isPBasisAwayFromBoundary_of_isBoundaryPSpanning {σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {N : ℕ} {τ : Fin N → Ω} (h : IsBoundaryPSpanning p w σ τ) :
    IsPBasisAwayFromBoundary p w σ τ := fun f hf => (h.1 f hf).elim fun K hK => ⟨p * K, hK⟩

end

def BoundaryPSpanningStableUnderStepKind (rel : ∀ {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ₀ : Subfield Ω} {K₀ : Set Ω}
    {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ), StepRecord p w σ.toUniformizationState → Prop) : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (N : ℕ) (τ : Fin N → Ω), rel w σ σ' rc → IsBoundaryPSpanning p w σ τ → IsBoundaryPSpanning p w σ' τ

def BoundaryPSpanningStableUnderStep : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (N : ℕ) (τ : Fin N → Ω), IsStepFull p w σ σ' rc → IsBoundaryPSpanning p w σ τ → IsBoundaryPSpanning p w σ' τ

def ExistsInitialState : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (n : ℕ), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    Algebra.trdeg κ l = n → Transcendental l T → ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮T⟯)) →
    Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ⟮T⟯) → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), IsAdjoinModel w κ l T A₀ → ∀ ψ ∈ A₀, ψ ≠ 0 →
      ∃ (σ₀ : ThickUniformizationState p w κ ((l ⊔ κ⟮T⟯ : IntermediateField κ Ω) : Set Ω) (n + 1)
          (Desingularization.rationalRank (Desingularization.restrict w (l ⊔ κ⟮T⟯))) (Desingularization.residueTrdeg κ (Desingularization.restrict w (l ⊔ κ⟮T⟯))) (ψ : Ω))
        (N : ℕ) (τ : Fin N → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)),
        (∀ i, τ i ∈ A₀) ∧ ThickLocalUniformization.IsPBasis p τ ∧ IsBoundaryPSpanning p w σ₀ (fun i => (τ i : Ω)) ∧
        BaseLeMonomialFractionRing p w ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) σ₀.ch ∧
        σ₀.U ∈ ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) ∧
        ((A₀.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) ⊆ adicCompletion w σ₀.centerSubring ∧
        ∃ b₀ : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInChart p w σ₀.ch (b₀ : Ω)

variable {p}

theorem boundaryPSpanningStableUnderStep_of_stepKinds
    (ha : BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRecentreStepFull p w σ σ' rc))
    (hb : BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsAdjoinRootStep p w σ σ' rc))
    (hc : BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRamifiedStepFull p w σ σ' rc))
    (hd : BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc)) : BoundaryPSpanningStableUnderStep.{u} p := by
  intro Ω _ _ _ w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ hrel
  rcases hrel with h | h | h | h
  · exact ha Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ h
  · exact hb Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ h
  · exact hc Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ h
  · exact hd Ω w hw κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ h

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
