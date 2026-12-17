import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussTupleWithFamilyParameters
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem thetaPushAdditive_of_transitionAddGaussClose (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y)
    (hM : PushedTransportsPoints Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hN : ThetaPushNearPoint Y) (hS : TransitionAddGaussClose Y) : ThetaPushAdditive Y := by
  intro c' c'' hG ϑ hϑ
  have htrL : IsSmall Y.Q.fieldRange := isSmall_fieldRange_embedding Y
  obtain ⟨d, hd⟩ := hB.gauss _ (isSmall_adjoinTuple_sup_fieldRange Y) X.e (fun _ => 1) (fun _ => one_pos)
  have hcd := isGaussTuple_append_familyParams Y hga d hd
  obtain ⟨j, hj, hjL, hjx⟩ := ChartDynamics.GaussStableDynamics.exists_isometry_extending_of_isGaussTuple hB htrL Y.Q.fieldRange.val (fun _ => rfl)
    (Fin.append c' c'') (Fin.append Y.c d) hG hcd
  have hjc' : ∀ i, j (c' i) = Y.c i := fun i => by simpa using hjx (Fin.castAdd X.e i)
  have hjc'' : ∀ i, j (c'' i) = d i := fun i => by
    have := hjx (Fin.natAdd X.e i)
    rwa [Fin.append_right, Fin.append_right] at this
  have hn : ∀ i, ‖Fin.append c' c'' i‖ = 1 := fun i => by
    have := hG.1 i
    have h2 : ‖Fin.append c' c'' i‖₊ = 1 := this
    rw [← coe_nnnorm, h2]; rfl
  have hc'le : ∀ i, ‖c' i‖ ≤ 1 := fun i => by simpa using (hn (Fin.castAdd X.e i)).le
  have hc''le : ∀ i, ‖c'' i‖ ≤ 1 := fun i => by
    have := (hn (Fin.natAdd X.e i)).le
    rwa [Fin.append_right] at this
  have hsle : ∀ i, ‖(c' + c'') i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hc'le i) (hc''le i))
  have hju : j Y.u = Y.u := by
    have hmem : Y.u ∈ Y.Q.fieldRange :=
      ⟨_, Y.Q_u ⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩ rfl⟩
    exact hjL ⟨Y.u, hmem⟩
  have hjq : ∀ r : K, j (pushedPoint Y r) = pushedPoint Y r := fun r => hjL ⟨pushedPoint Y r, ⟨_, rfl⟩⟩
  obtain ⟨-, ϑc, -, -, -, -, -, -, hϑc, -, hϑcn⟩ := exists_thetaPush_near_pushedPoint Y hF hM hN
  have heq : (j : Ω →ₐ[k] Ω).comp ϑ = ϑc := algHom_ext_of_eq_on_centerSubring X.C₁ _ _ fun b => by
    show j (ϑ b) = ϑc b
    rw [hϑ b, hϑc b]
    exact map_thetaPush_of_isometry Y hF true j hj (pushedPoint Y) (pushedPoint Y) (fun _ => rfl) c' Y.c hc'le hjq hjc' hju b
  have hϑn : ∀ f, ‖ϑ f‖ = ‖pushedPoint Y f‖ := fun f => by
    rw [← hj (ϑ f), ← hϑcn f, ← heq]; rfl
  obtain ⟨θ, hθ, hb⟩ := hS d hd ((j : Ω →ₐ[k] Ω).comp ϑ) fun b => by rw [heq]; exact hϑc b
  refine ⟨θ, hθ, fun b => ?_⟩
  have e1 := map_thetaPush_of_isometry Y hF true j hj ϑ ((j : Ω →ₐ[k] Ω).comp ϑ) hϑn c'' d hc''le (fun _ => rfl) hjc'' hju b
  have e2 := map_thetaPush_of_isometry Y hF true j hj (pushedPoint Y) (pushedPoint Y) (fun _ => rfl) (c' + c'') (Y.c + d) hsle hjq
    (fun i => by simp [hjc', hjc'']) hju b
  have := hb b
  rwa [← e1, ← e2, ← map_sub, hj, hj] at this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
