import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtendedActionEvaluation
open IntermediateField MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
universe u

theorem lettersExtendToGaussExtension (k Ω : Type u) [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] [Algebra k Ω] : ValuationAtlases.LettersExtendToGaussExtension k Ω := by
  intro _ K N a _ hG e ℓ hℓ
  refine ⟨⟨fun P s => extendedAct hG ℓ hℓ P s, fun f hf0 => ?_⟩, fun P s hP hs => ?_⟩
  · obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleHom_div (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) le_rfl f
    have hq0 : evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) q ≠ 0 := by
      intro h
      apply hf0
      rw [h, div_zero]
    have hp0 : evalTupleHom (le_sup_left : K ≤ adjoinParams K a) (mem_adjoinParams K a) p ≠ 0 := by
      intro h
      apply hf0
      rw [h, zero_div]
    obtain ⟨cp, hcp, gp, hgp, hvp⟩ := exists_extendedAct_evalTupleHom_eq_mul hG ℓ hℓ p hp0
    obtain ⟨cq, hcq, gq, hgq, hvq⟩ := exists_extendedAct_evalTupleHom_eq_mul hG ℓ hℓ q hq0
    have h1 : ∀ c : (restrictValuation (normValuation Ω) (adjoinParams K a)).integer, ‖valuationRingToField (adjoinParams K a) c - 1‖ < 1 →
        restrictValuation (normValuation Ω) (adjoinParams K a) (c : adjoinParams K a) = 1 := fun c hc => by
      change ‖valuationRingToField (adjoinParams K a) c‖₊ = 1
      exact NNReal.eq (by simpa using norm_eq_one_of_norm_sub_one_lt_one hc)
    have hq1 := h1 cq hcq
    have hi : C (invOfValuationOne cq hq1) * C cq - 1 ∈
        extendedMaximalIdeal (restrictValuation (normValuation Ω) (adjoinParams K a)) (restrictValuation (normValuation Ω) (adjoinParams K a)).integer e := by
      rw [← map_mul, invOfValuationOne_mul, map_one, sub_self]
      exact Ideal.zero_mem _
    have hg := isHenselianFunctionWithResidue_mul hgp (isHenselianFunctionWithResidue_inv hgq hi)
    rw [← map_mul] at hg
    refine ⟨cp * invOfValuationOne cq hq1, ?_, _, hg, fun P s hP hs => ?_⟩
    · change restrictValuation (normValuation Ω) (adjoinParams K a) ((cp : adjoinParams K a) * (cq : adjoinParams K a)⁻¹) = 1
      rw [map_mul, map_inv₀, h1 cp hcp, hq1, inv_one, mul_one]
    · change extendedAct hG ℓ hℓ P s (_ / _) = _
      rw [map_div₀, map_div₀, hvp P s ⟨hP, hs⟩, hvq P s ⟨hP, hs⟩]
      ring
  · obtain ⟨h1, h2, -⟩ := extendedAct_spec hG ℓ hℓ P s ⟨hP, hs⟩
    refine ⟨h1, fun i f hf => ?_⟩
    have hfa : f = ⟨a i, mem_adjoinParams K a i⟩ := Subtype.ext hf
    rw [hfa]
    exact h2 i

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
