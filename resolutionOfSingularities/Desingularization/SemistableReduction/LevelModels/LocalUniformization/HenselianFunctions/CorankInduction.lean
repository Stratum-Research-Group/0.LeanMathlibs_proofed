import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace StabilizingGaussExtensionCorankSucc

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def InductionDatumHypotheses (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {N : ℕ} (a : Fin N → Ω) : Prop :=
  Algebra.EssFiniteType k K₀ ∧ AlgebraicIndependent K₀ T ∧ HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀ ∧
  IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) ∧ IsFull (normValuation Ω) (adjoinParams K₀ T) ∧ 0 < N ∧ IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1

def InductionCallHypotheses (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {N : ℕ} (a : Fin N → Ω)
    (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (Ψ : Finset Ω) : Prop :=
  adjoinParams (adjoinParams K₀ T) a ≤ M ∧ Algebra.trdeg k M < Cardinal.aleph0 ∧ 1 < g ∧ IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A ∧
  ∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0

theorem hasStabilizingGaussExtension_of_corank_eq {c : ℕ} (h : StabilizingGaussExtensionExistsAtCorank k Ω c) (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration K₀ j T N a n) (hS : InductionDatumHypotheses K₀ T a)
    (hc : corank (adjoinParams K₀ T) = c) {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {Ψ : Finset Ω}
    (hC : InductionCallHypotheses K₀ T a M g A Ψ) : HasStabilizingGaussExtension k Ω K₀ j T N a n St M g A Ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  exact h p hB K₀ j T h1 h2 h3 h4 h5 hc N a h6 h7 n St M c1 c2 g c3 A c4 Ψ c5

end

end StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
