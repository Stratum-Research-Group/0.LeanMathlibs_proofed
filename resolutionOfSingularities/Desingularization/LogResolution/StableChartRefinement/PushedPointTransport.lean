import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.EmbeddingInClosureSubfield
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint

theorem pushedTransportsPoints {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
    {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}
    (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) : PushedTransportsPoints D.Y := by
  intro P hO _ s'' hG
  obtain ⟨j, hj, hjK, hju, hjs⟩ :=
    exists_isometric_algEquiv_extending hB D (P.comp (IntermediateField.inclusion le_sup_left)) hO s'' hG
  refine ⟨(j : Ω →ₐ[k] Ω).comp D.Y.Q, fun f => hj _, ?_, fun b f hf => ?_, fun θ hθ hs hPθ f => ?_⟩
  · show j (D.Y.Q _) = _
    rw [D.Y.Q_u _ rfl, hju]
  · show j (D.Y.Q f) = _
    rw [D.Y.Q_eq b f hf]
    exact fourthPointMap_evalPoint_map D j hj _ hjK hju s'' hjs b
  · subst hs
    have huM : D.Y.u ∈ adjoinTuple K (coordinateTuple D) := by simpa [coordinateTuple] using mem_adjoinTuple K (coordinateTuple D) (Fin.castAdd X.e 0)
    have hsM : ∀ i, D.Y.s' i ∈ adjoinTuple K (coordinateTuple D) := fun i => by
      simpa [coordinateTuple] using mem_adjoinTuple K (coordinateTuple D) (Fin.natAdd 1 i)
    have hσM : ∀ i, ((X.ν₄ : K) : Ω) * D.τ i ∈ adjoinTuple K (coordinateTuple D) := fun i => by
      rw [← scaledParams_div_gaussVariable]
      exact mul_mem (le_sup_left (a := K) (X.ν₄ : K).2) (div_mem (hsM i) huM)
    have hnear := norm_sub_le_mul_norm_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K (coordinateTuple D)) (mem_adjoinTuple K (coordinateTuple D)) le_rfl (isGaussTuple_coordinateTuple D)
      (χ₁ := (adjoinTuple K (coordinateTuple D)).val) (χ₂ := (j : Ω →ₐ[k] Ω).comp (adjoinTuple K (coordinateTuple D)).val) (fun x => rfl) hθ
      (fun x => by
        show ‖j (x : Ω) - (x : Ω)‖ ≤ θ * ‖(x : Ω)‖
        rw [hjK]; exact hPθ x)
      (fun i => by
        show coordinateTuple D i = j (coordinateTuple D i)
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · fin_cases i; simp [coordinateTuple, hju]
        · simp [coordinateTuple, hjs])
    have hMc : ∀ z ∈ (adjoinTuple K (coordinateTuple D) : Set Ω), ‖(j : Ω →+* Ω) z - z‖ ≤ θ * ‖z‖ := fun z hz =>
      hnear ⟨z, hz⟩
    show ‖j (D.Y.Q f) - D.Y.Q f‖ ≤ θ * ‖D.Y.Q f‖
    exact norm_sub_le_of_mem_closure (fun z => hj z) hMc _ (mem_closureSubfield_iff.1 (embedding_mem_closureSubfield hT hL D le_sup_left hσM huM f))

end PushedPoint
end Desingularization.LogResolution.PushedBall
