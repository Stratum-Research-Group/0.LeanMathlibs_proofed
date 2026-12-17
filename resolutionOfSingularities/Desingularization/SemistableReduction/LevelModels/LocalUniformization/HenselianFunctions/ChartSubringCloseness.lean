import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingFieldRangeTrdeg
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem norm_sub_le_mul_of_forall_chartSubring (C : ValuationChart (normValuation Ω) K) (A B : K →ₐ[k] Ω) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (h : ∀ b : chartSubring C, ‖B (b : K) - A (b : K)‖ ≤ θ * ‖A (b : K)‖) : ∀ f : K, ‖B f - A f‖ ≤ θ * ‖A f‖ := by
  have := isFractionRing_chartSubring C
  intro f
  obtain ⟨b₁, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := chartSubring C) f
  have hb₂0 : (b₂ : K) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb₂ (Subtype.ext h0)
  change ‖B ((b₁ : K) / (b₂ : K)) - A ((b₁ : K) / (b₂ : K))‖ ≤ θ * ‖A ((b₁ : K) / (b₂ : K))‖
  rw [map_div₀, map_div₀]
  set a₁ := A (b₁ : K); set a₂ := A (b₂ : K); set β₁ := B (b₁ : K); set β₂ := B (b₂ : K)
  have ha₂ : a₂ ≠ 0 := (map_ne_zero _).2 hb₂0
  have hβ₂ : β₂ ≠ 0 := (map_ne_zero _).2 hb₂0
  have h1 := h b₁
  have h2 := h b₂
  have hn : ‖β₂‖ = ‖a₂‖ := norm_eq_of_norm_sub_lt (lt_of_le_of_lt h2 (by
    have := norm_pos_iff.2 ha₂; nlinarith))
  have e : β₁ / β₂ - a₁ / a₂ = ((β₁ - a₁) * a₂ - a₁ * (β₂ - a₂)) / (β₂ * a₂) := by field_simp; ring
  rw [e, norm_div, norm_mul, hn, norm_div]
  have ha₂p : 0 < ‖a₂‖ := norm_pos_iff.2 ha₂
  rw [div_le_iff₀ (by positivity)]
  have h3 : ‖(β₁ - a₁) * a₂ - a₁ * (β₂ - a₂)‖ ≤ θ * ‖a₁‖ * ‖a₂‖ := by
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [norm_neg, norm_mul]
      calc ‖a₁‖ * ‖β₂ - a₂‖ ≤ ‖a₁‖ * (θ * ‖a₂‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = θ * ‖a₁‖ * ‖a₂‖ := by ring
  calc _ ≤ θ * ‖a₁‖ * ‖a₂‖ := h3
    _ = θ * (‖a₁‖ / ‖a₂‖) * (‖a₂‖ * ‖a₂‖) := by field_simp

theorem isClose_trans {P Q R : K →ₐ[k] Ω} (h1 : IsClose P Q) (h2 : IsClose Q R) : IsClose P R := by
  obtain ⟨θ₁, hθ₁, h1⟩ := h1
  obtain ⟨θ₂, hθ₂, h2⟩ := h2
  refine ⟨max θ₁ θ₂, max_lt hθ₁ hθ₂, fun f => ?_⟩
  have hQ : ‖Q f‖ = ‖P f‖ := by
    by_cases hf : P f = 0
    · have := h1 f; rw [hf, norm_zero, mul_zero, sub_zero] at this
      rw [hf, norm_zero]; exact le_antisymm this (norm_nonneg _)
    · exact norm_eq_of_norm_sub_lt (lt_of_le_of_lt (h1 f) (by
        have := norm_pos_iff.2 hf
        nlinarith [le_max_left θ₁ θ₂]))
  have e : R f - P f = (R f - Q f) + (Q f - P f) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [← hQ] at *
    exact (h2 f).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact (h1 f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
