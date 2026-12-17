import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussTupleExtraVariables
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem thetaPushAdditive_of_gaussShiftContraction (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y)
    (hM : PushedEmbeddingMovesWithPoint Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hN : ThetaPushNearShiftedPoint Y) (hS : GaussShiftContraction Y) : ThetaPushAdditive Y := by
  intro c' c'' hG ϑ hϑ
  have htrL : Algebra.trdeg k Y.Q.fieldRange < Cardinal.aleph0 := by
    rw [JacobianBound.trdeg_fieldRange]
    exact ChartCast.trdeg_adjoinTuple_lt_alephZero (PushedEmbedding.finite_trdeg X) _
  obtain ⟨d, hd⟩ := hB.gauss _ (trdeg_adjoinTuple_sup_fieldRange_finite Y) X.e (fun _ => 1) (fun _ => one_pos)
  have hcd := isGaussTuple_append_extraVariables Y hga d hd
  obtain ⟨j, hj, hjL, hjx⟩ := TowerExtensions.GenericShiftDynamics.exists_isometry_extend_of_isGaussTuple hB htrL Y.Q.fieldRange.val (fun _ => rfl)
    (Fin.append c' c'') (Fin.append Y.c d) hG hcd
  have hjc' : ∀ i, j (c' i) = Y.c i := fun i => by
    simpa using hjx (Fin.castAdd X.e i)
  have hjc'' : ∀ i, j (c'' i) = d i := fun i => by
    have h := hjx (Fin.natAdd X.e i)
    rwa [Fin.append_right, Fin.append_right] at h
  have hn : ∀ i, ‖Fin.append c' c'' i‖ = 1 := fun i => by
    have h1 := hG.1 i
    have h2 : ‖Fin.append c' c'' i‖₊ = 1 := h1
    rw [← coe_nnnorm, h2]
    rfl
  have hc'le : ∀ i, ‖c' i‖ ≤ 1 := fun i => by
    simpa using (hn (Fin.castAdd X.e i)).le
  have hc''le : ∀ i, ‖c'' i‖ ≤ 1 := fun i => by
    have h := (hn (Fin.natAdd X.e i)).le
    rwa [Fin.append_right] at h
  have hsle : ∀ i, ‖(c' + c'') i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc'le i) (hc''le i))
  have hju : j Y.u = Y.u := by
    have hmem : Y.u ∈ Y.Q.fieldRange :=
      ⟨_, Y.Q_u ⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩ rfl⟩
    exact hjL ⟨Y.u, hmem⟩
  have hjq : ∀ r : K, j (baseEmbedding Y r) = baseEmbedding Y r := fun r => hjL ⟨baseEmbedding Y r, ⟨_, rfl⟩⟩
  obtain ⟨-, ϑc, -, -, -, -, -, -, hϑc, -, hϑcn⟩ := exists_thetaPush_near_shifted_embedding Y hF hM hN
  have heq : (j : Ω →ₐ[k] Ω).comp ϑ = ϑc := algHom_ext_of_chartSubring X.C₁ _ _ fun b => by
    show j (ϑ b) = ϑc b
    rw [hϑ b, hϑc b]
    exact algEquiv_thetaPushOnChart_of_isometry Y hF true j hj (baseEmbedding Y) (baseEmbedding Y) (fun _ => rfl) c' Y.c hc'le hjq hjc' hju b
  have hϑn : ∀ f, ‖ϑ f‖ = ‖baseEmbedding Y f‖ := fun f => by
    rw [← hj (ϑ f), ← hϑcn f, ← heq]
    rfl
  obtain ⟨θ, hθ, hb⟩ := hS d hd ((j : Ω →ₐ[k] Ω).comp ϑ) fun b => by
    rw [heq]
    exact hϑc b
  refine ⟨θ, hθ, fun b => ?_⟩
  have e1 := algEquiv_thetaPushOnChart_of_isometry Y hF true j hj ϑ ((j : Ω →ₐ[k] Ω).comp ϑ) hϑn c'' d hc''le
    (fun _ => rfl) hjc'' hju b
  have e2 := algEquiv_thetaPushOnChart_of_isometry Y hF true j hj (baseEmbedding Y) (baseEmbedding Y) (fun _ => rfl) (c' + c'') (Y.c + d) hsle hjq
    (fun i => by simp [hjc', hjc'']) hju b
  have hbb := hb b
  rwa [← e1, ← e2, ← map_sub, hj, hj] at hbb

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
