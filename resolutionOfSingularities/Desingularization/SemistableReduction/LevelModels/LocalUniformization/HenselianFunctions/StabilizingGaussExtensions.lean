import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.StartingFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def StabilizingGaussExtensionExistsAtCorank (c : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T →
  HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀ → IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) → IsFull (normValuation Ω) (adjoinParams K₀ T) → corank (adjoinParams K₀ T) = c →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1 → ∀ (n : ℕ) (St : FlowConfiguration K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinParams (adjoinParams K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0) → HasStabilizingGaussExtension k Ω K₀ j T N a n St M g A Ψ

def IsFlowTranslate {L : IntermediateField k Ω} (A : FormalFlow L) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (z : B) (c : Ω) (Z : Set Ω) (π π' : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) : Prop :=
  (∀ f : B, (f : Ω) ∈ Z → π' f = π f) ∧ ∀ (f : L) (f' : B), (f : Ω) ∈ A.Sg → (f : Ω) = f' →
    ∃ co : ℕ → B, (∀ e, (co e : Ω) = A.coeff e f) ∧ HasSum (fun e => π (co e) * (π z * c) ^ e) (π' f')

def FlowRingFormIffBallForm : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω → ∀ (L : IntermediateField k Ω)
  (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R) (Z : Set Ω), (A.Sg : Set Ω) ⊆ C.R → (z : Ω) ≠ 0 → ‖(z : Ω)‖ < 1 →
  C.IsGroundMaximalIdealMultiple (z : Ω) → C.IsMonomial (z : Ω) → (∃ A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ A.Sg ∧ C.HasMonomialDenominatorsOver A₀) →
  (∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) →
  (FlowCoeffsIntegral A C (z : Ω) → ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') ∧
  ((∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 → ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π') →
      ∃ C', IsToricRefinement C C' ∧ FlowCoeffsIntegral A C' (z : Ω)) ∧
  (FlowCoeffsIntegral A C (z : Ω) → (HasUnitFlowCoeff A C (z : Ω) ↔ ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π'))

def StabilizingGaussExtensionCorankZero : Prop := StabilizingGaussExtensionExistsAtCorank k Ω 0

def StabilizingGaussExtensionCorankSucc : Prop := ∀ c : ℕ, (∀ c' ≤ c, StabilizingGaussExtensionExistsAtCorank k Ω c') → StabilizingGaussExtensionExistsAtCorank k Ω (c + 1)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def StabilizingGaussExtensionCorankSuccForHahnGround : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => StabilizingGaussExtensionCorankSucc gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords in
def StabilizingGaussExtensionCorankZeroForHahnGround : Prop := Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => StabilizingGaussExtensionCorankZero gr.Eb (AbsorbingWords.RealHahnSeriesField κ)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
