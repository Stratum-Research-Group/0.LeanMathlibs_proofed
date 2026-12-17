import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def StabilizingChartTheoremAtCorank (c : ℕ) : Prop := ∀ κg : Subfield Ω, ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), IsSmallFiniteTypeOverGround κg K₀ → AlgebraicIndependent K₀ T →
  HasLocalMonomializationAtThick κg (normValuation Ω) K₀ → IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ T) → IsFull (normValuation Ω) (adjoinTuple K₀ T) → corank κg (adjoinTuple K₀ T) = c →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1 → ∀ (n : ℕ) (St : FlowConfiguration κg K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinTuple (adjoinTuple K₀ T) a ≤ M → IsSmall M →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0) → ExistsStabilizingChart k Ω K₀ j T N a n St M g A Ψ

def IsFlowTranslate {L : IntermediateField k Ω} (A : FormalFlow L) {B : Subalgebra k Ω} (z : B) (c : Ω) (Z : Set Ω) (π π' : B →ₐ[k] Ω) : Prop :=
  (∀ f : B, (f : Ω) ∈ Z → π' f = π f) ∧ ∀ (f : L) (f' : B), (f : Ω) ∈ A.Sg → (f : Ω) = f' →
    ∃ co : ℕ → B, (∀ e, (co e : Ω) = A.coeff e f) ∧ HasSum (fun e => π (co e) * (π z * c) ^ e) (π' f')

def RingFormIffBallForm : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω → ∀ (L : IntermediateField k Ω)
  (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R) (Z : Set Ω), A.IsAffineOver κg → (A.Sg : Set Ω) ⊆ C.R → (z : Ω) ≠ 0 → ‖(z : Ω)‖ < 1 →
  C.IsMonomial (z : Ω) → (∃ A₀ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominators A₀) →
  (∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) →
  (ScaledCoeffsIntegral A C (z : Ω) → ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') ∧
  ((∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 → ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') →
      ∃ C', IsToricRefinement C C' ∧ ScaledCoeffsIntegral A C' (z : Ω)) ∧
  (ScaledCoeffsIntegral A C (z : Ω) → (ExistsScaledCoeffUnit A C (z : Ω) ↔ ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π'))

def StabilizingChartTheoremCorankZero : Prop := StabilizingChartTheoremAtCorank k Ω 0

def StabilizingChartTheoremCorankSucc : Prop := ∀ c : ℕ, (∀ c' ≤ c, StabilizingChartTheoremAtCorank k Ω c') → StabilizingChartTheoremAtCorank k Ω (c + 1)

end Desingularization.LogResolution.PushedBall

namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords in
def StabilizingChartTheoremCorankSuccHahn : Prop := StandingHypotheses.{u} fun k κ _ _ _ _ => StabilizingChartTheoremCorankSucc k (Desingularization.AbsorbingWords.RealHahnSeries κ)

open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords in
def StabilizingChartTheoremCorankZeroHahn : Prop := StandingHypotheses.{u} fun k κ _ _ _ _ => StabilizingChartTheoremCorankZero k (Desingularization.AbsorbingWords.RealHahnSeries κ)

end Desingularization.LogResolution.PushedBall
