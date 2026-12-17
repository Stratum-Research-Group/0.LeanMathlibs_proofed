import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppendShift
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem thetaAdditivity_of_thetaAdditiveNear (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y)
    (hM : MovesPointsOverValuation Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hN : ThetaNearPushedPoint Y) (hS : ThetaAdditiveNear Y) : ThetaAdditivity Y := by
  intro c' c'' hG ϑ hϑ
  have htrL : Algebra.trdeg k Y.Q.fieldRange < Cardinal.aleph0 := by
    rw [JacobianBound.trdeg_fieldRange]
    exact CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (PushedEmbedding.trdeg_finite X) _
  obtain ⟨d, hd⟩ := hB.gauss _ (trdeg_adjoin_sup_fieldRange_finite Y) X.e (fun _ => 1) (fun _ => one_pos)
  have hcd := isGaussTuple_append_shiftVar Y hga d hd
  obtain ⟨j, hj, hjL, hjx⟩ := BallDynamics.GenericPush.exists_isometry_extending_isGaussTuple hB htrL Y.Q.fieldRange.val (fun _ => rfl)
    (Fin.append c' c'') (Fin.append Y.c d) hG hcd
  have hjc' : ∀ i, j (c' i) = Y.c i := fun i => by simpa using hjx (Fin.castAdd X.e i)
  have hjc'' : ∀ i, j (c'' i) = d i := fun i => by
    have h := hjx (Fin.natAdd X.e i)
    rwa [Fin.append_right, Fin.append_right] at h
  have hn : ∀ i, ‖Fin.append c' c'' i‖ = 1 := fun i => by
    have h := hG.1 i
    have h2 : ‖Fin.append c' c'' i‖₊ = 1 := h
    rw [← coe_nnnorm, h2]
    rfl
  have hc'le : ∀ i, ‖c' i‖ ≤ 1 := fun i => by simpa using (hn (Fin.castAdd X.e i)).le
  have hc''le : ∀ i, ‖c'' i‖ ≤ 1 := fun i => by
    have h := (hn (Fin.natAdd X.e i)).le
    rwa [Fin.append_right] at h
  have hsle : ∀ i, ‖(c' + c'') i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc'le i) (hc''le i))
  have hju : j Y.u = Y.u := by
    have hmem : Y.u ∈ Y.Q.fieldRange :=
      ⟨_, Y.Q_u ⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩ rfl⟩
    exact hjL ⟨Y.u, hmem⟩
  have hjq : ∀ r : K, j (restrictedPoint Y r) = restrictedPoint Y r := fun r => hjL ⟨restrictedPoint Y r, ⟨_, rfl⟩⟩
  obtain ⟨-, ϑc, -, -, -, -, -, -, hϑc, -, hϑcn⟩ := exists_theta_near_pushedEmbedding Y hF hM hN
  have heq : (j : Ω →ₐ[k] Ω).comp ϑ = ϑc := algHom_ext_of_eq_on_chartSubring X.C₁ _ _ fun b => by
    show j (ϑ b) = ϑc b
    rw [hϑ b, hϑc b]
    exact map_thetaPushOnChart_of_isometry Y hF true j hj (restrictedPoint Y) (restrictedPoint Y) (fun _ => rfl) c' Y.c hc'le hjq hjc' hju b
  have hϑn : ∀ f, ‖ϑ f‖ = ‖restrictedPoint Y f‖ := fun f => by
    rw [← hj (ϑ f), ← hϑcn f, ← heq]
    rfl
  obtain ⟨θ, hθ, hb⟩ := hS d hd ((j : Ω →ₐ[k] Ω).comp ϑ) fun b => by
    rw [heq]
    exact hϑc b
  refine ⟨θ, hθ, fun b => ?_⟩
  have e1 := map_thetaPushOnChart_of_isometry Y hF true j hj ϑ ((j : Ω →ₐ[k] Ω).comp ϑ) hϑn c'' d hc''le
    (fun _ => rfl) hjc'' hju b
  have e2 := map_thetaPushOnChart_of_isometry Y hF true j hj (restrictedPoint Y) (restrictedPoint Y) (fun _ => rfl) (c' + c'') (Y.c + d) hsle hjq
    (fun i => by simp [hjc', hjc'']) hju b
  have h := hb b
  rwa [← e1, ← e2, ← map_sub, hj, hj] at h

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
