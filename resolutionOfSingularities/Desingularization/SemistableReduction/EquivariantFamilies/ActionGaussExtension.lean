import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.ActionExtensionEvaluation
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.HenselianFunctions.IsHenselianFunction Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.ActionExtension
universe u

theorem actionsExtendToGaussExtension (k Ω : Type u) [Field k] [Desingularization.PerfectBaseField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : FormalFlows.ActionsExtendToGaussExtension k Ω := by
  intro _ K N a _ hG e ℓ hℓ
  refine ⟨⟨fun P s => extendAct hG ℓ hℓ P s, fun f hf0 => ?_⟩, fun P s hP hs => ?_⟩
  · obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleInto_div (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) le_rfl f
    have hq0 : evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) q ≠ 0 := by
      intro h
      apply hf0
      rw [h, div_zero]
    have hp0 : evalTupleInto (le_sup_left : K ≤ adjoinTuple K a) (apply_mem_adjoinTuple K a) p ≠ 0 := by
      intro h
      apply hf0
      rw [h, zero_div]
    obtain ⟨cp, hcp, gp, hgp, hvp⟩ := extendAct_evalTupleInto_eq_mul_henselianFunction hG ℓ hℓ p hp0
    obtain ⟨cq, hcq, gq, hgq, hvq⟩ := extendAct_evalTupleInto_eq_mul_henselianFunction hG ℓ hℓ q hq0
    have h1 : ∀ c : (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer, ‖integerToAmbient (adjoinTuple K a) c - 1‖ < 1 →
        Desingularization.restrict (normValuation Ω) (adjoinTuple K a) (c : adjoinTuple K a) = 1 := fun c hc => by
      change ‖integerToAmbient (adjoinTuple K a) c‖₊ = 1
      exact NNReal.eq (by simpa using Desingularization.HenselianFunctions.IsHenselianFunction.norm_eq_one_of_norm_sub_one_lt_one hc)
    have hq1 := h1 cq hcq
    have hi : C (invOfValuationEqOne cq hq1) * C cq - 1 ∈
        Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)) (Desingularization.restrict (normValuation Ω) (adjoinTuple K a)).integer e := by
      rw [← map_mul, invOfValuationEqOne_mul, map_one, sub_self]
      exact Ideal.zero_mem _
    have hg := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul hgp (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_inv hgq hi)
    rw [← map_mul] at hg
    refine ⟨cp * invOfValuationEqOne cq hq1, ?_, _, hg, fun P s hP hs => ?_⟩
    · change Desingularization.restrict (normValuation Ω) (adjoinTuple K a) ((cp : adjoinTuple K a) * (cq : adjoinTuple K a)⁻¹) = 1
      rw [map_mul, map_inv₀, h1 cp hcp, hq1, inv_one, mul_one]
    · change extendAct hG ℓ hℓ P s (_ / _) = _
      rw [map_div₀, map_div₀, hvp P s ⟨hP, hs⟩, hvq P s ⟨hP, hs⟩]
      ring
  · obtain ⟨h1, h2, -⟩ := extendAct_spec hG ℓ hℓ P s ⟨hP, hs⟩
    refine ⟨h1, fun i f hf => ?_⟩
    have hfe : f = ⟨a i, apply_mem_adjoinTuple K a i⟩ := Subtype.ext hf
    rw [hfe]
    exact h2 i

end Desingularization.SemistableReduction.EquivariantActions
