import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtensions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

def CorankInductionAtCorank (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], normValuation Ω (p : Ω) < 1 → ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ → AlgebraicIndependent K₀ T →
  HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀ → IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) → IsFull (normValuation Ω) (adjoinParams K₀ T) → corank (adjoinParams K₀ T) = c →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1 → ∀ (n : ℕ) (St : FlowConfiguration K₀ j T N a n)
  (M : IntermediateField k Ω), adjoinParams (adjoinParams K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
  ∀ (g : ℝ≥0), 1 < g → ∀ A, IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A →
  ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0) → HasStabilizingGaussExtension k Ω K₀ j T N a n St M g A Ψ

def CorankInductionBase (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop := CorankInductionAtCorank k Ω 0

def CorankInductionStep (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] : Prop :=
  ∀ c : ℕ, (∀ c' ≤ c, CorankInductionAtCorank k Ω c') → CorankInductionAtCorank k Ω (c + 1)

theorem corankInduction_of_base_of_step {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] (hb : CorankInductionBase k Ω) (hs : CorankInductionStep k Ω) :
    CorankInduction k Ω := by
  have hall : ∀ c, CorankInductionAtCorank k Ω c := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      rcases c with _ | c
      · exact hb
      · exact hs c fun c' hc' => ih c' (Nat.lt_succ_of_le hc')
  intro p _ hp1 _ _ _ hB K₀ j T hE hA hMonomialLocalUniformization hV hF
  exact hall (corank (adjoinParams K₀ T)) p hp1 hB K₀ j T hE hA hMonomialLocalUniformization hV hF rfl

end Desingularization.SemistableReduction.LevelIdeals
