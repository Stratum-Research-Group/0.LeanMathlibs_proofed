import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FourthExtensionEvaluation
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
namespace PushedEmbedding

theorem pushedEmbeddingMovesWithPoint {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [Desingularization.PerfectBaseField k] [IsAlgClosed Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
    {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}
    (hB : LargeField k Ω) (hT : HenselianFunctionsAreRestrictedPowerSeries.{u}) (hL : HenselianValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) : PushedEmbeddingMovesWithPoint D.Y := by
  intro P hO _ s'' hG
  obtain ⟨j, hj, hjK, hju, hjs⟩ :=
    exists_isometric_algEquiv_extending hB D (P.comp (IntermediateField.inclusion le_sup_left)) hO s'' hG
  refine ⟨(j : Ω →ₐ[k] Ω).comp D.Y.Q, fun f => hj _, ?_, fun b f hf => ?_, fun θ hθ hs hPθ f => ?_⟩
  · show j (D.Y.Q _) = _
    rw [D.Y.Q_u _ rfl, hju]
  · show j (D.Y.Q f) = _
    rw [D.Y.Q_eq b f hf]
    exact algEquiv_fourthExtensionMap_evalPoint D j hj _ hjK hju s'' hjs b
  · subst hs
    have huM : D.Y.u ∈ adjoinTuple K (appendSlope D) := by
      simpa [appendSlope] using mem_adjoinTuple K (appendSlope D) (Fin.castAdd X.e 0)
    have hsM : ∀ i, D.Y.s' i ∈ adjoinTuple K (appendSlope D) := fun i => by
      simpa [appendSlope] using mem_adjoinTuple K (appendSlope D) (Fin.natAdd 1 i)
    have hσM : ∀ i, ((X.ν₄ : K) : Ω) * D.τ i ∈ adjoinTuple K (appendSlope D) := fun i => by
      rw [← pushVariables_div_parameter]
      exact mul_mem (le_sup_left (a := K) (X.ν₄ : K).2) (div_mem (hsM i) huM)
    have hnear := norm_sub_le_mul_of_isGaussTuple_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K (appendSlope D)) (mem_adjoinTuple K (appendSlope D)) le_rfl (isGaussTuple_appendSlope D)
      (χ₁ := (adjoinTuple K (appendSlope D)).val) (χ₂ := (j : Ω →ₐ[k] Ω).comp (adjoinTuple K (appendSlope D)).val) (fun x => rfl) hθ
      (fun x => by
        show ‖j (x : Ω) - (x : Ω)‖ ≤ θ * ‖(x : Ω)‖
        rw [hjK]
        exact hPθ x)
      (fun i => by
        show appendSlope D i = j (appendSlope D i)
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · fin_cases i
          simp [appendSlope, hju]
        · simp [appendSlope, hjs])
    have hMc : ∀ z ∈ (adjoinTuple K (appendSlope D) : Set Ω), ‖(j : Ω →+* Ω) z - z‖ ≤ θ * ‖z‖ :=
      fun z hz => hnear ⟨z, hz⟩
    show ‖j (D.Y.Q f) - D.Y.Q f‖ ≤ θ * ‖D.Y.Q f‖
    exact norm_sub_le_mul_of_mem_closure (fun z => hj z) hMc _ (mem_topologicalClosure_iff.1 (embedding_mem_topologicalClosure hT hL D le_sup_left hσM huM f))

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
