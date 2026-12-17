import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.AmbientFieldStatements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FramedShifts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

def CorankInduction (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], normValuation Ω (p : Ω) < 1 → ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T →
  HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀ → IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) → IsFull (normValuation Ω) (adjoinParams K₀ T) →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1 → ∀ (n : ℕ) (St : FlowConfiguration K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinParams (adjoinParams K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0) → HasStabilizingGaussExtension k Ω K₀ j T N a n St M g A Ψ

def ChartTheoremFromInduction : AmbientStatement.{u} := fun _ _ g Ω _ _ _ _ =>
  IsAmbientFieldOfGround g Ω → IsLargeExtension g.Eb Ω → CorankInduction g.Eb Ω → FormalFlowRadiusProperties g.Eb Ω → FamiliesExtendToGaussExtensions g.Eb Ω → FlowExtendsToGaussExtension g.Eb Ω → ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω (normValuation Ω) →
  TorusInvariantValuationIsGauss g.Eb Ω → ExistsFramedShiftOfCoordinateShift g.Eb Ω → ChartTheorem g.Eb Ω

theorem isLargeExtension_of_isAmbientField {k : Type u} [Field k] {vk : Valuation k ℝ≥0} (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued vk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] (h : IsAmbientField vk Ω) : IsLargeExtension k Ω where
  ground := by
    have e : (normValuation Ω).comap (algebraMap k Ω) = vk := Valuation.ext fun c => NNReal.eq (h.compat c)
    rw [e]; exact hg
  ext := h.ext
  gauss := h.gauss

end Desingularization.SemistableReduction.LevelIdeals
