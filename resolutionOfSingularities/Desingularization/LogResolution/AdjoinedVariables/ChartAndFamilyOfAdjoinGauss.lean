import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdjoinedVariables.AdjoinGaussVariable
import Desingularization.LogResolution.AdjoinedVariables.AdjoinedVariablesOutput
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChart
open Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

open Classical in
theorem chartAndFamilyWithAdjoinedVariables_of_adjoin_gauss (hFamExt : FamiliesExtend k Ω) (hAxisExt : FlowExtendsToGaussExtension k Ω) (hAxisFacts : FormalFlowRadiusProperties k Ω)
    (hTorELU : TorusInvariantIsGaussExtension k Ω) (hTorStab : TorusStability k Ω) [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : IsLargeHahnField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (hS : IsInductionLevel κg K₀ T a)
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra k Ω} {Ψ : Finset Ω}
    (hC : IsInductionInput κg K₀ T a M g A Ψ) {u : Ω} {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1)
    (hGu : IsGaussTuple (normValuation Ω) M.val ![u] ![r]) :
    ∃ St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u]) N a (n + 2),
      IsInductionLevel κg K₀ (Fin.append T ![u]) a ∧
      corank κg (adjoinTuple K₀ (Fin.append T ![u])) = corank κg (adjoinTuple K₀ T) ∧
      IsInductionInput κg K₀ (Fin.append T ![u]) a (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin k {u}) (insert u Ψ) ∧
      (ExistsStabilizingChart k Ω K₀ (j + 1) (Fin.append T ![u]) N a (n + 2) St' (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin k {u})
          (insert u Ψ) → ∃ (s : ℕ) (u' : Fin s → Ω) (c : Fin s → ℝ≥0),
            ChartAndFamilyWithAdjoinedVariables k Ω K₀ j T N a n St M g A Ψ (1 + s) (Fin.append ![u] u') (Fin.append ![r] c)) := by
  classical
  obtain ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ := hS
  have hInitialLocalMonomialization := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.hasLocalMonomialization_of_torusActions hTorELU hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩) hHasLocalMonomialization hF
  obtain ⟨-, hLocUnifOfBase⟩ := hTorELU κg K₀ j T N a hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩)
  have hExtendsToAdjoin := hLocUnifOfBase hInitialLocalMonomialization
  have hGuA : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a).val ![u] ![r] := isGaussTuple_of_le hC.1 hGu
  obtain ⟨St', ι, -, hFF, hAx, hVV, ha', -⟩ :=
    exists_flowConfiguration_append_of_automorphismFamily hFamExt hAxisExt hAxisFacts hB St hN ha hV.1 hr0 hr1 hGuA (_root_.Desingularization.LogResolution.PushedBall.StabilizingChart.refl _ a) (refl_hasGroupLaw _ a) rfl
      (fun _ => rfl)
  obtain ⟨hS', hcor', hC'⟩ := isInductionLevel_append_and_corank_eq hB ⟨hE, hAI, hHasLocalMonomialization, hV, hF, hN, ha⟩ hExtendsToAdjoin hC hr0 hr1 hGu ha'
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := hGu.1 0
    simp [h0] at h1
    exact hr0.ne' (by simpa using h1.symm)
  refine ⟨St', hS', hcor', ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, fun ψ hψ => ?_⟩,
    exists_witness_fin_append_of_output_append translationCoeffsUniqueOnAdjoin Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankSucc.centerSubalgebraSupAdjoin hTorStab hFamExt hB St hN hr0 hr1 hC.1 hGu St' ι hFF hAx hVV ha'
      hS'.2.2.2.1.1 hV.1 hC.2.2.2.1⟩
  rcases Finset.mem_insert.1 hψ with rfl | hψ
  · exact ⟨mem_adjoinTuple_append_single K₀ T ψ, hu0⟩
  · exact hC'.2.2.2.2 ψ hψ

end StabilizingChart
end Desingularization.LogResolution.PushedBall
