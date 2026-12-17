import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CorankInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding StabilizingGaussExtensionExistsAtCorank StabilizingGaussExtensionCorankSucc
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace InductionStep
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding StabilizingGaussExtensionExistsAtCorank StabilizingGaussExtensionCorankSucc
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc hiding hasStabilizingGaussExtension_of_corank_eq
section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem inductionAt_apply {c : ℕ} (h : InductionAt k Ω c) (p : ℕ) [Fact p.Prime] (hp1 : normValuation Ω (p : Ω) < 1) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration K₀ j T N a n) (hS : InductionDatumHypotheses K₀ T a)
    (hc : corank (adjoinParams K₀ T) = c) {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {Ψ : Finset Ω}
    (hC : InductionCallHypotheses K₀ T a M g A Ψ) : HasStabilizingGaussExtension k Ω K₀ j T N a n St M g A Ψ :=
  h p hp1 hB K₀ j T hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hc N a hS.2.2.2.2.2.1 hS.2.2.2.2.2.2 n St M hC.1
    hC.2.1 g hC.2.2.1 A hC.2.2.2.1 Ψ hC.2.2.2.2

end

end InductionStep
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
