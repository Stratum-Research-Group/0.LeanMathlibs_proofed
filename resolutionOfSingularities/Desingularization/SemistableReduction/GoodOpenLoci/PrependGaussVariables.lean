import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GoodOpenLoci.AdjoinGaussVariable
import Desingularization.SemistableReduction.GoodOpenLoci.ChartWithGaussVariables
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilization
open Desingularization.SemistableReduction.FormalFlows.FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem exists_configuration_adjoin_gauss_prepend_vars (hFamExt : FamiliesExtendToGaussExtensions k Ω) (hAxisExt : FormalFlowExtendsToGauss k Ω) (hAxisFacts : FormalFlowRadiusProperties k Ω)
    (hTorELU : TorusInvariantGaussAndLocalMonomialization k Ω) (hTorStab : StableAtOfTorusComposite k Ω) [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : LargeField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FormalFlowConfiguration K₀ j T N a n) (hS : InductionDatumCondition K₀ T a)
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω}
    (hC : AmbientDataCondition K₀ T a M g A Ψ) {u : Ω} {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1)
    (hGu : IsGaussTuple (normValuation Ω) M.val ![u] ![r]) :
    ∃ St' : FormalFlowConfiguration K₀ (j + 1) (Fin.append T ![u]) N a (n + 2),
      InductionDatumCondition K₀ (Fin.append T ![u]) a ∧
      corank (adjoinTuple K₀ (Fin.append T ![u])) = corank (adjoinTuple K₀ T) ∧
      AmbientDataCondition K₀ (Fin.append T ![u]) a (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin k {u}) (insert u Ψ) ∧
      (FlowStabilizationConclusion k Ω K₀ (j + 1) (Fin.append T ![u]) N a (n + 2) St' (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin k {u})
          (insert u Ψ) → ∃ (s : ℕ) (u' : Fin s → Ω) (c : Fin s → ℝ≥0),
            ExistsChartWithGaussVariables k Ω K₀ j T N a n St M g A Ψ (1 + s) (Fin.append ![u] u') (Fin.append ![r] c)) := by
  classical
  obtain ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ := hS
  have hInitialLocalMonomialization := FlowStabilizationCorankSucc.hasLocalMonomialization_of_atAllEmbeddings hHasLocalMonomialization
  obtain ⟨-, hLocUnifOfBase⟩ := hTorELU K₀ j T N a hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩)
  have hExtendsToAdjoin := hLocUnifOfBase hInitialLocalMonomialization
  have hGuA : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val ![u] ![r] := MonomialElements.isGaussTuple_of_le hC.1 hGu
  obtain ⟨St', ι, -, hFF, hAx, hVV, ha', -⟩ :=
    exists_configuration_adjoin_gauss_of_family hFamExt hAxisExt hAxisFacts hB St hN ha hV.1 hr0 hr1 hGuA (reflFamily _ a) (reflFamily_isGroupLaw _ a) rfl
      (fun _ => rfl)
  obtain ⟨hS', hcor', hC'⟩ := inductionDatumCondition_append_and_corank_eq hB ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ hExtendsToAdjoin hC hr0 hr1 hGu ha'
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := hGu.1 0
    simp [h0] at h1
    exact hr0.ne' (by simpa using h1.symm)
  refine ⟨St', hS', hcor', ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, fun ψ hψ => ?_⟩,
    exists_witnessed_output_of_append translationCoeffsDeterminedByAdjoin centerSubalgebraSupAdjoin hTorStab hFamExt hB St hN hr0 hr1 hC.1 hGu St' ι hFF hAx hVV ha'
      hS'.2.2.2.1.1⟩
  rcases Finset.mem_insert.1 hψ with rfl | hψ
  · exact ⟨mem_adjoinTuple_append_singleton K₀ T ψ, hu0⟩
  · exact hC'.2.2.2.2 ψ hψ

end FlowStabilization
end Desingularization.SemistableReduction.FormalFlows
