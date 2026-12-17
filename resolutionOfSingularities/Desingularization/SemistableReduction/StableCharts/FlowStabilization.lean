import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FormalFlows
import Desingularization.SemistableReduction.EquivariantFamilies.ThetaActions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FlowStabilizationAtCorank (c : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T →
  HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀ → Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) → IsFullValuation (normValuation Ω) (adjoinTuple K₀ T) → corank (adjoinTuple K₀ T) = c →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 → ∀ (n : ℕ) (St : FormalFlowConfiguration K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinTuple (adjoinTuple K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) → FlowStabilizationConclusion k Ω K₀ j T N a n St M g A Ψ

def IsFlowTranslate {L : IntermediateField k Ω} (A : FormalFlow L) {B : Subalgebra k Ω} (z : B) (c : Ω) (Z : Set Ω) (π π' : B →ₐ[k] Ω) : Prop :=
  (∀ f : B, (f : Ω) ∈ Z → π' f = π f) ∧ ∀ (f : L) (f' : B), (f : Ω) ∈ A.Sg → (f : Ω) = f' →
    ∃ co : ℕ → B, (∀ e, (co e : Ω) = A.coeff e f) ∧ HasSum (fun e => π (co e) * (π z * c) ^ e) (π' f')

def ScaledCoeffsInChartIffBall : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω → ∀ (L : IntermediateField k Ω)
  (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : C.R) (Z : Set Ω), (A.Sg : Set Ω) ⊆ C.R → (z : Ω) ≠ 0 → ‖(z : Ω)‖ < 1 →
  C.IsMonomial (z : Ω) → (∃ A₀ : Subalgebra k Ω, IsAffineModel (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominatorsOver A₀) →
  (∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) →
  (ScaledCoeffsInChart A C (z : Ω) → ∀ π, InUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', InUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') ∧
  ((∀ π, InUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 → ∃ π', InUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') →
      ∃ C', IsToricRefinement C C' ∧ ScaledCoeffsInChart A C' (z : Ω)) ∧
  (ScaledCoeffsInChart A C (z : Ω) → (HasUnitScaledCoeff A C (z : Ω) ↔ ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, InUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', InUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π'))

def FlowStabilizationCorankZero : Prop := FlowStabilizationAtCorank k Ω 0

def FlowStabilizationCorankSucc : Prop := ∀ c : ℕ, (∀ c' ≤ c, FlowStabilizationAtCorank k Ω c') → FlowStabilizationAtCorank k Ω (c + 1)

end Desingularization.SemistableReduction.FormalFlows

namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords in
def FlowStabilizationCorankSuccHahn : Prop := UnderStandingHypotheses.{u} fun k κ _ _ _ _ => FlowStabilizationCorankSucc k (Desingularization.AbsorbingWords.RealHahnSeries κ)

open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords in
def FlowStabilizationCorankZeroHahn : Prop := UnderStandingHypotheses.{u} fun k κ _ _ _ _ => FlowStabilizationCorankZero k (Desingularization.AbsorbingWords.RealHahnSeries κ)

end Desingularization.SemistableReduction.FormalFlows
