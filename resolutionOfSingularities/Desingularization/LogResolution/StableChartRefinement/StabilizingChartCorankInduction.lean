import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FlowExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def IsInductionLevel (κg : Subfield Ω) (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {N : ℕ} (a : Fin N → Ω) : Prop :=
  IsSmallFiniteTypeOverGround κg K₀ ∧ AlgebraicIndependent K₀ T ∧ HasLocalMonomializationAtThick κg (normValuation Ω) K₀ ∧
  IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ T) ∧ IsFull (normValuation Ω) (adjoinTuple K₀ T) ∧ 0 < N ∧ IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1

def IsInductionInput (κg : Subfield Ω) (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {N : ℕ} (a : Fin N → Ω)
    (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra k Ω) (Ψ : Finset Ω) : Prop :=
  adjoinTuple (adjoinTuple K₀ T) a ≤ M ∧ IsSmall M ∧ 1 < g ∧ IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A ∧
  ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0

theorem existsStabilizingChart_of_stabilizingChartTheoremAtCorank {c : ℕ} (h : StabilizingChartTheoremAtCorank k Ω c) (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.IsPerfectPrimeField k]
    [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration κg K₀ j T N a n) (hS : IsInductionLevel κg K₀ T a)
    (hc : corank κg (adjoinTuple K₀ T) = c) {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω}
    (hC : IsInductionInput κg K₀ T a M g A Ψ) : ExistsStabilizingChart k Ω K₀ j T N a n St M g A Ψ :=
  h κg p hB K₀ j T hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hc N a hS.2.2.2.2.2.1 hS.2.2.2.2.2.2 n St M hC.1
    hC.2.1 g hC.2.2.1 A hC.2.2.2.1 Ψ hC.2.2.2.2

end

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
