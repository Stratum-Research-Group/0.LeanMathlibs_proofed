import Desingularization.WeakFactorization.SncPreservation.GradedStage.BlowupOfGradedStage
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.SemistableReduction.StableCharts.StableChartsInAllAmbients
import Desingularization.SemistableReduction.SncBlowups.ClosureIdealProducts
import Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl.StrictStepProducts
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.SncPreservation
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials Desingularization.LogResolution.LocallyPrincipalBlowup

universe u

theorem principalizationStep (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] : PrincipalizationStep k := by
  intro K _ _ j G X π hSt
  obtain ⟨c, -, hc⟩ := hSt.exists_chain
  set A : Desingularization.SemistableReduction.Cubes.LocalizedFrame k := ⟨K, j, hSt.frame, c, hSt.pullback_principal⟩ with hA
  have hE : Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k A.effectiveDim := Desingularization.SemistableReduction.strong_embedded_local_uniformization k p A.effectiveDim
  have hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties k p A.effectiveDim hE
  have hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.varietyProperties k p A.effectiveDim hE
  have hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties k p A.effectiveDim hE
  have hS : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties k p A.effectiveDim hE
  have hSB : Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties k p A.effectiveDim hE
  have hSO : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps k p A.effectiveDim hE
  have hSI : Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAboveStrata k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.exists_blowup_snc_above_strata k p A.effectiveDim hE
  have hLI : Desingularization.SemistableReduction.SingularLocusIdeals.GoodSncLociStableIdeals k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.goodSncLociStableIdeals k p A.effectiveDim hE
  have hSF : Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.boundaryStrataProperties k p A.effectiveDim hE
  have hCD : Desingularization.SemistableReduction.Cubes.CodimLeDimAddRank k := Desingularization.SemistableReduction.LocalRefinement.LogRegularChartPropositions.codim_le_dim_add_rank k p A.effectiveDim hE
  obtain ⟨φ, hφ, hφiff⟩ := (hLI A).2
  have hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R := fun R hR h1 => (hφiff R hR).1 h1
  have hsm : A.ExistsIdealSeeingOfSmaller (A.effectiveDim + A.rank) 0 := fun B _ =>
    Desingularization.SemistableReduction.LocalRefinement.ResolutionTheorems.localRefinementUpToDim Desingularization.SemistableReduction.FormalFlows.existsStableChartAdaptedToAxesInAllAmbients k p B.effectiveDim B le_rfl
  obtain ⟨I₁, hI₁, hiso, hsncI⟩ := hSI A φ (A.effectiveDim + A.rank) 0 hφ hsncφ (hCD A) hsm
  obtain ⟨hI₁X, hI₁inv, hI₁off⟩ := (hc I₁).1 hI₁
  have hStY : GradedStage G (_root_.Desingularization.LogRegularModels.normalizedBlowup X I₁) (_root_.Desingularization.LogRegularModels.pullback X π) := hSt.blowup hI₁X hI₁inv hI₁off
  obtain ⟨c', -, hc'⟩ := hStY.exists_chain
  set A' : Desingularization.SemistableReduction.Cubes.LocalizedFrame k := ⟨K, j, hStY.frame, c', hStY.pullback_principal⟩ with hA'
  have hfin : {ξ | IsGenericPointOfStratum A φ ξ 1}.Finite := (hSF A φ hφ hsncφ).2.1.subset fun ξ h => ⟨1, h⟩
  set l := hfin.toFinset.toList with hl
  have hmem : ∀ ξ, ξ ∈ l ↔ Desingularization.SemistableReduction.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ 1 := fun ξ => by
    rw [hl, Finset.mem_toList, Set.Finite.mem_toFinset]; rfl
  have hnd : l.Nodup := Finset.nodup_toList _
  have hY : ∀ ξ ∈ l, ξ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I₁ := fun ξ h => hiso ξ ((hmem ξ).1 h).1 ((hmem ξ).1 h).2.1
  have hstr' : ∀ ξ ∈ l, Desingularization.SemistableReduction.SingularLocusIdeals.IsGenericPointOfStratum A' Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal ξ 1 := by
    intro ξ h
    obtain ⟨hξX, -, C, hsnc, hc0, hr⟩ := (hmem ξ).1 h
    refine ⟨show ξ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I₁ from hY ξ h, show (1 : K) ∈ (ξ : Set K) from ξ.one_mem, ?_⟩
    show ∃ C : _root_.Desingularization.LogRegularModels.LogCoordinates ξ (_root_.Desingularization.LogRegularModels.pullback X π ξ), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ C.c = 0 ∧ C.r = 1
    rw [hI.pull_self hSt.stage.isNormalVariety hSt.stage.isCoherentIdeal hξX]
    exact ⟨C, hsnc, hc0, hr⟩
  have hσst : A'.IsStable (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l) :=
    Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.isStable_listProdClosureIdeal hSO A' l fun ξ h => Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isStable_closureIdeal_of_rank_one hB hV hI hS hSB A' (hstr' ξ h)
  obtain ⟨hσI, hσinv, hσoff⟩ := (hc' _).1 hσst
  obtain ⟨N, hN⟩ := Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl.list_exists_uniform_bound _ l fun ξ h => Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl.exists_pow_mem_of_stratum_rank_one hB hV hI hS A ((hmem ξ).1 h)
  refine ⟨I₁, Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.listProdClosureIdeal l, N + 1, hI₁X, hI₁inv, hI₁off, hStY, hσI, hσinv, ?_, hσoff, ?_,
    Nat.succ_pos _, ?_⟩
  · intro R hR
    refine Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl.isPrincipalAt_strictStep_prod l fun ξ h => ?_
    by_cases hRξ : R ≤ ξ
    · have hsncR : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal R := hsncI ξ 1 one_pos ((hmem ξ).1 h) R hR hRξ
      obtain ⟨C, hsnc⟩ : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings A'.F.π R := hsncR
      obtain ⟨i, hi⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.exists_closureIdeal_eq_span_monomialBase_of_rank_one hB hV hI hS A' (show R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X I₁ from hR) C hsnc
        (hstr' ξ h) hRξ
      exact ⟨_, hi⟩
    · exact Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl.isPrincipalAt_closureIdeal_of_not_le hRξ
  · intro R hR h1
    obtain ⟨ξ, hξ, hRξ⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsBlowupSncAtNextStratum.exists_le_of_one_not_mem_listProdClosureIdeal l h1
    obtain ⟨C, -⟩ := hsncI ξ 1 one_pos ((hmem ξ).1 hξ) R hR hRξ
    exact ⟨C⟩
  · intro R hR hsnc
    have h1 : (1 : K) ∈ φ R := (hφiff R hR).2 hsnc
    refine ⟨hiso R hR h1, ?_⟩
    rw [hI.pull_self hSt.stage.isNormalVariety hSt.stage.isCoherentIdeal hR]
    exact Desingularization.LogResolution.LocallyPrincipalBlowup.PrincipalControl.exists_pow_mem_of_principal hB hV hI hS A hφ.1.1 hsncφ hR h1 (hSt.stage.isPrincipalAt R hR) l hnd
      (fun ξ h => (hmem ξ).2 h)
      (N + 1) fun ξ h f hf => hN ξ h (N + 1) (Nat.le_succ N) f hf

end Desingularization.WeakFactorization.SncPreservation
