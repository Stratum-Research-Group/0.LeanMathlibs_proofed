import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def BoundaryCoordIsMonomial : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l : IntermediateField κ Ω)
    (C : CoordinateChart p w κ l) (i : Fin (Desingularization.rationalRank (Desingularization.restrict w l))), IsMonomialInChart p w C (C.boundary p w i)

def StepPairsMonomial : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (β' βb : Ω),
      RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) β' →
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (backwardMonomial σ rc β') ∧
      ∀ pr ∈ stepPairsFull p w σ rc (backwardMonomial σ rc β') β' βb,
        (pr.1 = 0 ∨ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) pr.1) ∧
        (pr.2 = 0 ∨ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) pr.2)

def AdjoinRootRecordPairsMonomial : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σn σnn : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ)
    (rc : StepRecord p w σ.toUniformizationState) (rcn : StepRecord p w σn.toUniformizationState), IsAdjoinRootStep p w σ σn rc →
    (IsRamifiedStepFull p w σn σnn rcn ∨ IsExchangeStepFull p w σn σnn rcn) → rcn.j = rc.j → rcn.a = rc.a →
    ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (βnn : Ω),
      RefinesStateBoundary d σn.toUniformizationState → RefinesStateBoundary d σnn.toUniformizationState → IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) βnn →
      ∀ pr ∈ adjoinRootRecordPairs p w σn rcn βnn rc.f rc.a (p ^ rc.j),
        (pr.1 = 0 ∨ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) pr.1) ∧
        (pr.2 = 0 ∨ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) pr.2)

def StepPairsFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (β β' βb : Ω),
    (stepPairsFull p w σ rc β β' βb).Finite

def AdjoinRootRecordPairsFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω)
    (σn : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rcn : StepRecord p w σn.toUniformizationState) (βnn : Ω) (f : Polynomial Ω) (a : Ω) (q : ℕ),
    (adjoinRootRecordPairs p w σn rcn βnn f a q).Finite

section
variable {p}
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem refines_of_stepRel {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState}
    (h : IsStepFull p w σ σ' rc) : RefinesMonomially p w σ.ch rc.Sp := by
  rcases h with h | h | h | h
  · exact h.2.1
  · exact h.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.1

theorem isAdjoinRootStep_of_stepRel_of_kind_eq_three {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState}
    (h : IsStepFull p w σ σ' rc) (hk : rc.kind = 3) : IsAdjoinRootStep p w σ σ' rc := by
  rcases h with h | h | h | h
  · exact absurd (h.1.symm.trans hk) (by decide)
  · exact h
  · exact absurd (h.1.symm.trans hk) (by decide)
  · exact absurd (h.1.symm.trans hk) (by decide)

theorem isRamifiedStepFull_or_isExchangeStepFull_of_stepRel {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState}
    (h : IsStepFull p w σ σ' rc) (hk : rc.kind = 1 ∨ rc.kind = 2) :
    IsRamifiedStepFull p w σ σ' rc ∨ IsExchangeStepFull p w σ σ' rc := by
  rcases h with h | h | h | h
  · rcases hk with hk | hk <;> exact absurd (h.1.symm.trans hk) (by decide)
  · rcases hk with hk | hk <;> exact absurd (h.1.symm.trans hk) (by decide)
  · exact Or.inl h
  · exact Or.inr h

theorem chartPairs_finite (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : (chartPairs p w σ).Finite := by
  refine ((Set.finite_range fun i => (σ.ch.boundary p w i, (1 : Ω))).union
    (Set.finite_range fun i => (((σ.ch.y i : σ.ch.S) : Ω), (1 : Ω)))).subset ?_
  intro pr hpr
  rcases hpr with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

end

section
variable {p}

theorem one_mem_hatIn_subring {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) : (1 : Ω) ∈ adicCompletion w R :=
  ⟨fun _ => 1, fun N => by simp, fun ε hε => ⟨0, fun N _ => by simpa using hε⟩⟩

theorem hatMonomial_one {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω} {N : ℕ}
    {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) : IsMonomialInCompletion w d.R.toSubring (fun k => ((d.x k : d.R) : Ω)) 1 :=
  ⟨1, one_mem_hatIn_subring w _, one_ne_zero, by simpa using one_mem_hatIn_subring w d.R.toSubring, 0, by simp⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
