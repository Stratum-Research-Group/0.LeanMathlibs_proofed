import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilizingGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.InductionOnGaussTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExpansionCoeffUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CenterSubalgebraSupAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowConfigurationCorank
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)]

theorem exists_flowConfiguration_succ_corank_eq (hStartM : ExistsGaussStartFamily.{u}) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)))
    (hFamExt : FamiliesExtendToGaussExtensions gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hAxisExt : FlowExtendsToGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (hAxisFacts : FormalFlowRadiusProperties gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hTorELU : TorusInvariantValuationIsGauss gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (hTorStab : StableAtOfTorusComposite gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hrk : ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ) (hH : Desingularization.SemistableReduction.EqualCharHahnFields.IsCompatibleHahnEmbedding gr κ)
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField gr.Eb] [CompleteSpace (AbsorbingWords.RealHahnSeriesField κ)] [IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ)] (hB : IsLargeExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ))
    {K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N : ℕ} {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {n : ℕ}
    (St : FlowConfiguration K₀ j T N a n) (hS : InductionDatumHypotheses K₀ T a) (hc : 0 < corank (adjoinParams K₀ T))
    {M : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {g : ℝ≥0} {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)} {Ψ : Finset (AbsorbingWords.RealHahnSeriesField κ)}
    (hC : InductionCallHypotheses K₀ T a M g A Ψ) :
    ∃ (u₀ : AbsorbingWords.RealHahnSeriesField κ) (St' : FlowConfiguration K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (t₀ : Fin (n + 2)) (j₀ : Fin N),
      Nonempty (AbsorbingWords.StartingFamilyData (St'.family t₀) j₀) ∧ InductionDatumHypotheses K₀ (Fin.append T ![u₀]) a ∧
      corank (adjoinParams K₀ (Fin.append T ![u₀])) = corank (adjoinParams K₀ T) ∧
      ∃ (M' : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)) (A' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) (AbsorbingWords.RealHahnSeriesField κ)) (Ψ' : Finset (AbsorbingWords.RealHahnSeriesField κ)),
        InductionCallHypotheses K₀ (Fin.append T ![u₀]) a M' g A' Ψ' ∧
        (HasStabilizingGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2) St' M' g A' Ψ' →
          HasStabilizingGaussExtension gr.Eb (AbsorbingWords.RealHahnSeriesField κ) K₀ j T N a n St M g A Ψ) := by
  classical
  obtain ⟨hE, hAI, hMonomialLocalUniformization, hV, hF, hN, ha⟩ := hS
  have hInitialMonomialLocalUnif := hasMonomialLocalUniformization_of_everywhere hMonomialLocalUniformization
  obtain ⟨hGT, hLocUnifOfBase⟩ := hTorELU K₀ j T N a hE hAI ha (fun i => by
    obtain ⟨t, ht⟩ := St.tori i
    exact ⟨St.family t, ht⟩)
  have hExtendsToAdjoin := hLocUnifOfBase hInitialMonomialLocalUnif
  have hT0 : ∀ i, T i ≠ 0 := fun i => hAI.ne_zero i
  have hpos := hasPositiveCorank_of_corank_pos _ hc
  obtain ⟨u₀, r₀, hr0, hr1, hGu, Φ, ⟨sd⟩, hΦgrp, -, hΦu, hΦT⟩ := hStartM kk gr κ p hrk hH K₀ j T hE hGT hT0 hMonomialLocalUniformization
    (adjoinParams K₀ T) rfl hV hExtendsToAdjoin hF hpos N a ⟨0, hN⟩ ha M hC.1 hC.2.1
  have hGuA : IsGaussTuple (normValuation (AbsorbingWords.RealHahnSeriesField κ)) (adjoinParams (adjoinParams K₀ T) a).val ![u₀] ![r₀] := MonomialElements.isGaussTuple_of_le hC.1 hGu
  obtain ⟨St', ι, hΦeq, hFF, hAx, hVV, ha'⟩ :=
    exists_flowConfiguration_extension_of_isGaussTuple hFamExt hAxisExt hAxisFacts hB St hN ha hV.1 hr0 hr1 hGuA Φ hΦgrp hΦu hΦT
  obtain ⟨hS', hcor', hC'⟩ := inductionHypotheses_append_of_isGaussTuple hB hDiv ⟨hE, hAI, hMonomialLocalUniformization, hV, hF, hN, ha⟩ hExtendsToAdjoin hc hC hr0 hr1 hGu ha'
  have hu0 : u₀ ≠ 0 := by
    intro h0
    have h1 := hGu.1 0
    simp [h0] at h1
    exact hr0.ne' (by simpa using h1.symm)
  refine ⟨u₀, St', Fin.natAdd n 0, ⟨0, hN⟩, ?_, hS', hcor', M ⊔ (gr.Eb)⟮u₀⟯, A ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing gr.Eb (normValuation (AbsorbingWords.RealHahnSeriesField κ))) {u₀}, insert u₀ Ψ,
    ⟨hC'.1, hC'.2.1, hC'.2.2.1, hC'.2.2.2.1, fun ψ hψ => ?_⟩,
    hasStabilizingGaussExtension_of_append_gaussVariable expansionCoeffUniqueOnAdjoin centerSubalgebra_sup_adjoin_eq hTorStab hFamExt hB St hN hr0 hr1 hC.1 hGu St' ι hFF hAx hVV ha'
      hS'.2.2.2.1.1⟩
  · rw [hΦeq]; exact nonempty_startingFamilyData_cast _ Φ sd
  · rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact ⟨mem_adjoinParams_append_last K₀ T ψ, hu0⟩
    · exact hC'.2.2.2.2 ψ hψ

end
end FlowConfigurationCorank
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
