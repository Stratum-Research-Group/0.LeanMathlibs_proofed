import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometricShift
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem shiftParams_div_gaussVariable (D : PushedEmbeddingData X L) (i : Fin X.e) : D.Y.s' i / D.Y.u = D.τ i := by
  rw [D.hs' i, mul_div_cancel_left₀ _ (gaussVariable_ne_zero D)]

theorem map_fourthExtension_evalPoint [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedEmbeddingData X L) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (P₀ : K →ₐ[k] Ω) (hjK : ∀ x : K, j x = P₀ x) (hju : j D.Y.u = D.Y.u) (s'' : Fin X.e → Ω)
    (hjs : ∀ i, j (D.Y.s' i) = s'' i) (b : chartSubring X.C₃) :
    j (X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (D.Y.s' i / D.Y.u)) b) =
      X.T₄ (evalPoint (restrictPoint P₀ (chartSubring X.C₄)) fun i => P₀ (X.ν₄ : K) * (s'' i / D.Y.u)) b := by
  have hσ : ∀ i, ‖((X.ν₄ : K) : Ω) * (D.Y.s' i / D.Y.u)‖ ≤ 1 := fun i => by
    rw [shiftParams_div_gaussVariable]; exact norm_fourthScale_mul_scaledPoint_le_one D i
  have h := apply_comp_of_isHenselianFunctionWithResidue (X.h₄.hf b (castToRefinedChartRing X b) rfl) (j : Ω →+* Ω) (fun z => hj z) _ (isAdmissiblePoint_evalPoint_of_norm_le_one X.C₄ hσ)
  have e : (j : Ω →+* Ω).comp (evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (D.Y.s' i / D.Y.u)) =
      evalPoint (restrictPoint P₀ (chartSubring X.C₄)) fun i => P₀ (X.ν₄ : K) * (s'' i / D.Y.u) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [evalPoint, restrictPoint, hjK]
    · intro i
      simp [evalPoint, hjK, hju, hjs]
  rw [e] at h
  exact h.symm

theorem baseEmbedding_mem_closureSubfield [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L)
    {M : IntermediateField k Ω} (hKM : K ≤ M) (hσM : ∀ i, ((X.ν₄ : K) : Ω) * D.τ i ∈ M) (x : K) :
    D.Q₀ x ∈ closureSubfield M := by
  have hb : ∀ b : chartSubring X.C₃, D.Q₀ (b : K) ∈ closureSubfield M := by
    intro b
    obtain ⟨c, -, -, hc3, hc4⟩ := exists_hasSum_fourthExtension_evalPoint hT hL X b
    have hs := hc4 _ (norm_fourthScale_mul_scaledPoint_le_one D)
    rw [← D.hQ₀] at hs
    rw [← hs.tsum_eq]
    refine tsum_mem (Subfield.isClosed_topologicalClosure _) fun d => mul_mem ?_ ?_
    · exact closure_mono (fun y hy => hKM hy) (hc3 d)
    · exact prod_mem fun i _ => pow_mem (mem_closureSubfield_of_mem (hσM i)) _
  have := isFractionRing_chartSubring X.C₃
  obtain ⟨b₁, b₂, -, rfl⟩ := IsFractionRing.div_surjective (A := chartSubring X.C₃) x
  rw [map_div₀]
  exact div_mem (hb b₁) (hb b₂)

theorem embedding_mem_closureSubfield [CompleteSpace Ω] (hT : HenselianIsRestrictedPowerSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L)
    {M : IntermediateField k Ω} (hKM : K ≤ M) (hσM : ∀ i, ((X.ν₄ : K) : Ω) * D.τ i ∈ M)
    (huM : D.Y.u ∈ M) (f : adjoinParams K ![D.Y.u]) : D.Y.Q f ∈ closureSubfield M := by
  have hev : ∀ q : MvPolynomial (Fin 1) K, eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q ∈ closureSubfield M := by
    intro q
    rw [AbsorbingWords.StartingAction.eval₂_eq_sum_support]
    refine sum_mem fun d _ => mul_mem (baseEmbedding_mem_closureSubfield hT hL D hKM hσM _) (prod_mem fun i _ => pow_mem ?_ _)
    fin_cases i
    exact mem_closureSubfield_of_mem huM
  obtain ⟨q₁, q₂, rfl⟩ := exists_eq_evalTupleHom_div le_sup_left (mem_adjoinParams K ![D.Y.u]) le_rfl f
  rw [map_div₀, embedding_evalTupleHom, embedding_evalTupleHom]
  exact div_mem (hev q₁) (hev q₂)

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
