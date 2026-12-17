import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InductionOnGaussTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExpansionCoeffUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebraSupAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc

section
variable {kk : Type u} [Field kk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)]

theorem _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_gaussVariable_extension_of_corank_pos (hStartM : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsStartingFamilyForHahnGround.{u}) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)))
    (hFamExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FamiliesExtendToGaussExtensions gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (hAxisExt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowExtendsToGaussExtension gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ))
    (hAxisFacts : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlowRadiusProperties gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (hTorELU : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.TorusInvariantValuationIsGauss gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (hTorStab : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ))
    (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hrk : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ) (hH : Desingularization.SemistableReduction.LevelSubrings.IsHahnEmbedding gr κ)
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb] [CompleteSpace (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ))
    {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N : ℕ} {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {n : ℕ}
    (St : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ j T N a n) (hS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a) (hc : 0 < Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.corank (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T))
    {M : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ))) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {Ψ : Finset (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)}
    (hC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ T a M g A Ψ) :
    ∃ (u₀ : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (St' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (t₀ : Fin (n + 2)) (j₀ : Fin N),
      Nonempty (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingFamilyData (St'.family t₀) j₀) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ (Fin.append T ![u₀]) a ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.corank (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ (Fin.append T ![u₀])) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.corank (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) ∧
      ∃ (M' : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ))) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (Ψ' : Finset (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)),
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.InductionCallHypotheses K₀ (Fin.append T ![u₀]) a M' g A' Ψ' ∧
        (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasStabilizingGaussExtension gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' M' g A' Ψ' →
          Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HasStabilizingGaussExtension gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) K₀ j T N a n St M g A Ψ) := by
  classical
  obtain ⟨hE, hAI, hMonomialLocalUniformization, hV, hF, hN, ha⟩ := hS
  have hInitialMonomialLocalUnif := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasMonomialLocalUniformization_of_everywhere hMonomialLocalUniformization
  obtain ⟨hGT, hLocUnifOfBase⟩ := hTorELU K₀ j T N a hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩)
  have hExtendsToAdjoin := hLocUnifOfBase hInitialMonomialLocalUnif
  have hT0 : ∀ i, T i ≠ 0 := fun i => hAI.ne_zero i
  have hpos := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasPositiveCorank_of_corank_pos _ hc
  obtain ⟨u₀, r₀, hr0, hr1, hGu, Φ, ⟨sd⟩, hΦgrp, -, hΦu, hΦT⟩ := hStartM kk gr κ p hrk hH K₀ j T hE hGT hT0 hMonomialLocalUniformization
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) rfl hV hExtendsToAdjoin hF hpos N a ⟨0, hN⟩ ha M hC.1 hC.2.1
  have hGuA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).val ![u₀] ![r₀] := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hC.1 hGu
  obtain ⟨St', ι, hΦeq, hFF, hAx, hVV, ha'⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.exists_flowConfiguration_extension_of_isGaussTuple hFamExt hAxisExt hAxisFacts hB St hN ha hV.1 hr0 hr1 hGuA Φ hΦgrp hΦu hΦT
  obtain ⟨hS', hcor', hC'⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.inductionHypotheses_append_of_isGaussTuple hB hDiv ⟨hE, hAI, hMonomialLocalUniformization, hV, hF, hN, ha⟩ hExtendsToAdjoin hc hC hr0 hr1 hGu ha'
  have hu0 : u₀ ≠ 0 := by
    intro h0
    have h1 := hGu.1 0
    simp [h0] at h1
    exact hr0.ne' (by simpa using h1.symm)
  refine ⟨u₀, St', Fin.natAdd n 0, ⟨0, hN⟩, ?_, hS', hcor', M ⊔ (gr.Eb)⟮u₀⟯, A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ))) {u₀}, insert u₀ Ψ,
    ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, fun ψ hψ => ?_⟩,
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.hasStabilizingGaussExtension_of_append_gaussVariable Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.expansionCoeffUniqueOnAdjoin Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.centerSubalgebra_sup_adjoin_eq hTorStab hFamExt hB St hN hr0 hr1 hC.1 hGu St' ι hFF hAx hVV ha'
      hS'.2.2.2.1.1⟩
  · rw [hΦeq]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.nonempty_startingFamilyData_cast _ Φ sd
  · rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.mem_adjoinParams_append_last K₀ T ψ, hu0⟩
    · exact hC'.2.2.2.2 ψ hψ

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
