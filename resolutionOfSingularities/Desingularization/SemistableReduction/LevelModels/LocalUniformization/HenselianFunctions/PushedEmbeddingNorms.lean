import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddingData
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · have h1 := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at h1
    exact h1.trans (max_le h.le le_rfl)
  · have h2 := IsUltrametricDist.norm_add_le_max a (-(a - b))
    rw [norm_neg, show a + -(a - b) = b by ring] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem norm_scaledPoint (D : PushedEmbeddingData X L) (i : Fin X.e) : ‖D.τ i‖ = D.Y.ru⁻¹ := by
  have h := (norm_le_norm_eval₂_of_isGaussTuple D.hτc).1 (Fin.castAdd X.e i)
  simpa using h

theorem pushedEmbedding_radius_pos (D : PushedEmbeddingData X L) : 0 < D.Y.ru := D.Y.ru_pos

theorem nnnorm_fourthScale_lt_radius (D : PushedEmbeddingData X L) : ‖((X.ν₄ : K) : Ω)‖₊ < D.Y.ru := by
  have h1 := X.ν_le.2.2
  have hρ : 0 < X.ρ := zero_lt_one.trans X.ρ_gt
  have h2 : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ < X.ρ * D.Y.ru := h1.trans_lt D.Y.ru_gt
  exact (mul_lt_mul_iff_right₀ hρ).1 h2

theorem norm_fourthScale_mul_scaledPoint_le_one (D : PushedEmbeddingData X L) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * D.τ i‖ ≤ 1 := by
  rw [norm_mul, norm_scaledPoint]
  have h := nnnorm_fourthScale_lt_radius D
  have h0 := pushedEmbedding_radius_pos D
  have h2 : ‖((X.ν₄ : K) : Ω)‖ < D.Y.ru := by exact_mod_cast h
  rw [NNReal.coe_inv]
  rw [mul_inv_le_iff₀ (by exact_mod_cast h0), one_mul]
  exact h2.le

theorem henselianFunctionRingOps (A : Type u) [CommRing A] [CompleteSpace Ω] [IsAlgClosed Ω] (I : Ideal A) : HenselianFunctionRingOps A Ω I :=
  henselianFunction_properties.2.1 A Ω I

theorem norm_baseEmbedding_sub_lt_one [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedEmbeddingData X L) (b : chartSubring X.C₃) :
    ‖D.Q₀ (b : K) - ((b : K) : Ω)‖ < 1 ∧ ‖D.Q₀ (b : K)‖ ≤ 1 := by
  rw [D.hQ₀]
  have hf := X.h₄.hf b (castToRefinedChartRing X b) rfl
  have h := (henselianFunctionRingOps _ _).2.2.2.2.1 _ _ hf _ (isAdmissiblePoint_evalPoint_of_norm_le_one X.C₄ (norm_fourthScale_mul_scaledPoint_le_one D))
  simpa [evalPoint, restrictPoint_apply, castToRefinedChartRing] using h

theorem exists_baseEmbedding_boundaryCoord_eq_mul [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedEmbeddingData X L) (i : Fin X.C₃.r) :
    ∃ hx : X.C₃.x i ∈ K, ∃ ε : Ω, ‖ε - 1‖ < 1 ∧ D.Q₀ ⟨X.C₃.x i, hx⟩ = X.C₃.x i * ε := by
  have hx : X.C₃.x i ∈ K := mem_of_mem_ring X.C₃ (X.C₃.x_mem i).1
  refine ⟨hx, ?_⟩
  let b : chartSubring X.C₃ := ⟨⟨X.C₃.x i, hx⟩, (X.C₃.x_mem i).1⟩
  have hmono : X.C₃.IsMonomial ((b : K) : Ω) := X.C₃.isMonomial_boundaryCoord i
  obtain ⟨y, hy, hyT⟩ := X.h₄.unit b (castToRefinedChartRing X b) rfl hmono
  have hadm := isAdmissiblePoint_evalPoint_of_norm_le_one X.C₄ (norm_fourthScale_mul_scaledPoint_le_one D)
  have h := (henselianFunctionRingOps _ _).2.2.2.2.1 _ _ hy _ hadm
  refine ⟨y (evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * D.τ i), by simpa using h.1, ?_⟩
  have hq := D.hQ₀ b
  rw [hyT _ hadm] at hq
  simpa [evalPoint, restrictPoint_apply, castToRefinedChartRing, b] using hq

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
