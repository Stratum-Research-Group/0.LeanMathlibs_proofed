import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.LocalUniformizationDefs
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

namespace NormValuationTrivialOnBase

theorem isTrivialOnBase_normValuation {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := by
  intro c hc
  rw [NormedField.valuation_apply, ← NNReal.coe_inj]
  simpa using hk c hc

end NormValuationTrivialOnBase

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem localUniformizationOfValuedFunctionFields (n : ℕ) : LocalUniformizationOfValuedFunctionFields k n := by
  intro Ω _ _ _ _ hk hMonomialUniformization K₀ hK₀ htr Q
  have hw := NormValuationTrivialOnBase.isTrivialOnBase_normValuation hk
  let e : K₀ ≃ₐ[k] Q.fieldRange := AlgEquiv.ofInjectiveField Q
  have hF : Algebra.EssFiniteType k Q.fieldRange :=
    Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  have htF : Algebra.trdeg k Q.fieldRange ≤ n := by
    rw [← e.trdeg_eq]
    exact htr
  by_cases htriv : ∀ f ∈ Q.fieldRange, f ≠ 0 → normValuation Ω f = 1
  · exact Charts.TrivialOnBase.localUniformizationOfTrivial_of_isTrivialOnBase hw _ hF htriv
  · push Not at htriv
    obtain ⟨f, hfF, hf0, hf1⟩ := htriv
    have hV : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) Q.fieldRange) := by
      refine ⟨hF, fun c hc => hw c hc, ⟨f, hfF⟩, ?_, hf1⟩
      show normValuation Ω f ≠ 0
      simpa using hf0
    exact Charts.TrivialOnBase.localUniformizationOfRestrict_of_isTrivialOnBase hw _ hF (hMonomialUniformization _ _ hV htF)

end Desingularization.SemistableReduction.CubeTranslations
