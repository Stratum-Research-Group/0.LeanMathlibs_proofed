import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableAdjunction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GoodOpenLocus.GaussAdjoinInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace AdjoinGaussVariable
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Classical in
theorem exists_adjoin_gaussVar_existsStableChart (hFamExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions k Ω) (hAxisExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowExtendsToGaussExtension k Ω) (hAxisFacts : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlowRadiusProperties k Ω)
    (hTorELU : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TorusInvariantValuationIsGauss k Ω) (hTorStab : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite k Ω) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) (hS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a)
    {M : IntermediateField k Ω} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {Ψ : Finset Ω}
    (hC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ) {u : Ω} {r : ℝ≥0} (hr0 : 0 < r) (hr1 : r < 1)
    (hGu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) M.val ![u] ![r]) :
    ∃ St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u]) N a (n + 2),
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ (Fin.append T ![u]) a ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.corank (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u])) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.corank (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ (Fin.append T ![u]) a (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {u}) (insert u Ψ) ∧
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasStabilizingGaussExtension k Ω K₀ (j + 1) (Fin.append T ![u]) N a (n + 2) St' (M ⊔ k⟮u⟯) g (A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) {u})
          (insert u Ψ) → ∃ (s : ℕ) (u' : Fin s → Ω) (c : Fin s → ℝ≥0),
            Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.ExistsStableChartAfterGaussAdjoin k Ω K₀ j T N a n St M g A Ψ (1 + s) (Fin.append ![u] u') (Fin.append ![r] c)) := by
  classical
  obtain ⟨hE, hAI, hMonomialLocalUnif, hV, hF, hN, ha⟩ := hS
  have hInitialMonomialLocalUnif := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasMonomialLocalUniformization_of_everywhere hMonomialLocalUnif
  obtain ⟨-, hLocUnifOfBase⟩ := hTorELU K₀ j T N a hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩)
  have hExtendsToAdjoin := hLocUnifOfBase hInitialMonomialLocalUnif
  have hGuA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).val ![u] ![r] := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hC.1 hGu
  obtain ⟨St', ι, -, hFF, hAx, hVV, ha', -⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.AdjoinGaussVariable.exists_flowConfiguration_extend_by_gaussVar hFamExt hAxisExt hAxisFacts hB St hN ha hV.1 hr0 hr1 hGuA (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.AdjoinGaussVariable.reflFamily _ a) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.AdjoinGaussVariable.reflFamily_hasGroupLaw _ a) rfl
      (fun _ => rfl)
  obtain ⟨hS', hcor', hC'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.inductionHypotheses_append_gaussVariable hB hDiv ⟨hE, hAI, hMonomialLocalUnif, hV, hF, hN, ha⟩ hExtendsToAdjoin hC hr0 hr1 hGu ha'
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 := hGu.1 0
    simp [h0] at h1
    exact hr0.ne' (by simpa using h1.symm)
  refine ⟨St', hS', hcor', ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, fun ψ hψ => ?_⟩,
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_inductionOutputWitness_of_append Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.expansionCoeffUniqueOnAdjoin Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.centerSubalgebra_sup_adjoin_eq hTorStab hFamExt hB St hN hr0 hr1 hC.1 hGu St' ι hFF hAx hVV ha'
      hS'.2.2.2.1.1⟩
  rcases Finset.mem_insert.1 hψ with rfl | hψ
  · exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams_append_last K₀ T ψ, hu0⟩
  · exact hC'.2.2.2.2 ψ hψ

end AdjoinGaussVariable
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
