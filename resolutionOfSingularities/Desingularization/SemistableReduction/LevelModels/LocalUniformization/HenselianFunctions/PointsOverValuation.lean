import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FourthExtensionEval
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

namespace PushedEmbedding

theorem movesPointsOverValuation_pushedEmbedding {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
    {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}
    (hB : IsLargeExtension k Ω) (hT : HenselianIsRestrictedPowerSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) : MovesPointsOverValuation D.Y := by
  intro P hO _ s'' hG
  obtain ⟨j, hj, hjK, hju, hjs⟩ :=
    exists_isometric_algEquiv_map_shiftParams hB D (P.comp (IntermediateField.inclusion le_sup_left)) hO s'' hG
  refine ⟨(j : Ω →ₐ[k] Ω).comp D.Y.Q, fun f => hj _, ?_, fun b f hf => ?_, fun θ hθ hs hPθ f => ?_⟩
  · show j (D.Y.Q _) = _
    rw [D.Y.Q_u _ rfl, hju]
  · show j (D.Y.Q f) = _
    rw [D.Y.Q_eq b f hf]
    exact map_fourthExtension_evalPoint D j hj _ hjK hju s'' hjs b
  · subst hs
    have huM : D.Y.u ∈ adjoinParams K (unitAndCoords D) := by
      simpa [unitAndCoords] using mem_adjoinParams K (unitAndCoords D) (Fin.castAdd X.e 0)
    have hsM : ∀ i, D.Y.s' i ∈ adjoinParams K (unitAndCoords D) := fun i => by
      simpa [unitAndCoords] using mem_adjoinParams K (unitAndCoords D) (Fin.natAdd 1 i)
    have hσM : ∀ i, ((X.ν₄ : K) : Ω) * D.τ i ∈ adjoinParams K (unitAndCoords D) := fun i => by
      rw [← shiftParams_div_gaussVariable]
      exact mul_mem (le_sup_left (a := K) (X.ν₄ : K).2) (div_mem (hsM i) huM)
    have hnear := norm_algHom_sub_le_of_isGaussTuple (le_sup_left : K ≤ adjoinParams K (unitAndCoords D)) (mem_adjoinParams K (unitAndCoords D)) le_rfl (isGaussTuple_unitAndCoords D)
      (χ₁ := (adjoinParams K (unitAndCoords D)).val) (χ₂ := (j : Ω →ₐ[k] Ω).comp (adjoinParams K (unitAndCoords D)).val) (fun x => rfl) hθ
      (fun x => by
        show ‖j (x : Ω) - (x : Ω)‖ ≤ θ * ‖(x : Ω)‖
        rw [hjK]
        exact hPθ x)
      (fun i => by
        show unitAndCoords D i = j (unitAndCoords D i)
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · fin_cases i
          simp [unitAndCoords, hju]
        · simp [unitAndCoords, hjs])
    have hMc : ∀ z ∈ (adjoinParams K (unitAndCoords D) : Set Ω), ‖(j : Ω →+* Ω) z - z‖ ≤ θ * ‖z‖ :=
      fun z hz => hnear ⟨z, hz⟩
    show ‖j (D.Y.Q f) - D.Y.Q f‖ ≤ θ * ‖D.Y.Q f‖
    exact norm_sub_le_mul_of_mem_closure (fun z => hj z) hMc _ (mem_closureSubfield_iff.1 (embedding_mem_closureSubfield hT hL D le_sup_left hσM huM f))

end PushedEmbedding

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
