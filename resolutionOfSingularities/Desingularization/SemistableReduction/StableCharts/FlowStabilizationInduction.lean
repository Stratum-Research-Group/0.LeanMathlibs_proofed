import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CoordinateFamilyTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def InductionDatumCondition (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {N : ℕ} (a : Fin N → Ω) : Prop :=
  Algebra.EssFiniteType k K₀ ∧ AlgebraicIndependent K₀ T ∧ HasLocalMonomializationAtAllEmbeddings (normValuation Ω) K₀ ∧
  Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) ∧ IsFullValuation (normValuation Ω) (adjoinTuple K₀ T) ∧ 0 < N ∧ IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1

def AmbientDataCondition (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) {N : ℕ} (a : Fin N → Ω)
    (M : IntermediateField k Ω) (g : ℝ≥0) (A : Subalgebra k Ω) (Ψ : Finset Ω) : Prop :=
  adjoinTuple (adjoinTuple K₀ T) a ≤ M ∧ Algebra.trdeg k M < Cardinal.aleph0 ∧ 1 < g ∧ IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) A ∧
  ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0

theorem flowStabilizationAtCorank_apply {c : ℕ} (h : FlowStabilizationAtCorank k Ω c) (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.PerfectBaseField k]
    [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FormalFlowConfiguration K₀ j T N a n) (hS : InductionDatumCondition K₀ T a)
    (hc : corank (adjoinTuple K₀ T) = c) {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω}
    (hC : AmbientDataCondition K₀ T a M g A Ψ) : FlowStabilizationConclusion k Ω K₀ j T N a n St M g A Ψ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hS
  obtain ⟨c1, c2, c3, c4, c5⟩ := hC
  exact h p hB K₀ j T h1 h2 h3 h4 h5 hc N a h6 h7 n St M c1 c2 g c3 A c4 Ψ c5

end

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
