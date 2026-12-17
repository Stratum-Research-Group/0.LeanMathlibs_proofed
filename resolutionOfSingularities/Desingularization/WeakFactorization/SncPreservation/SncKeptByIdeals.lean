import Desingularization.WeakFactorization.SncPreservation.SingleBlowupFromTwo
import Desingularization.WeakFactorization.SncPreservation.PrincipalSumStep
import Desingularization.SemistableReduction.SeriesFamilies.StableSncRefinement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMaps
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

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def SncKeptByIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : _root_.Desingularization.LogRegularModels.TorusGrading k K j) (X : _root_.Desingularization.LogRegularModels.Model k K)
  (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K), GradedStage G X π →
  ∃ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X a ∧ G.IsInvariantIdeal X a ∧ Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π a ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X a, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π) R) ∧ ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R → R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X a

theorem good_kept_by_ideal_of_char_prime (p : ℕ) [Fact p.Prime] [CharP k p] : GoodAfterBlowupKeepingSnc k :=
  goodAfterBlowupKeepingSnc_of_principalSum k p (goodnessStepOfPrincipalSum k p)

theorem snc_kept_by_ideal_of_char_prime (p : ℕ) [Fact p.Prime] [CharP k p] : SncKeptByIdeal k := by
  intro K _ _ j G X π h
  
  obtain ⟨l, hl, hli, hlo, hlreg, hlkeep⟩ := good_kept_by_ideal_of_char_prime k p K j G X π h
  
  obtain ⟨c, -, hc⟩ := h.exists_chain
  let A : LocalizedFrame k := ⟨K, j, h.frame, c, h.pullback_principal⟩
  have hSR : ExistsStableSncRefinement k :=
    Desingularization.SemistableReduction.LocalRefinement.LogChartPropositions.existsStableSncRefinement k p 0
      (Desingularization.SemistableReduction.strong_embedded_local_uniformization k p 0)
  
  obtain ⟨a, ha, hlies, hkeep, hsnc⟩ := hSR A l ((hc l).2 ⟨hl, hli, hlo⟩)
  obtain ⟨ha₁, ha₂, ha₃⟩ := (hc a).1 ha
  refine ⟨a, ha₁, ha₂, ha₃, ?_, ?_⟩
  · intro R' hR'
    obtain ⟨R, hR, hd⟩ := hlies R' hR'
    exact (hsnc R' hR' R hR hd (hlreg R hR)).1
  · intro R hR hsncR
    apply hkeep R (hlkeep R hR hsncR)
    have hpull : _root_.Desingularization.LogRegularModels.pullback X π R = π R :=
      Desingularization.SemistableReduction.SchemeModels.ValuationCenters.pull_eq_self_of_mem
        h.stage.isNormalVariety h.stage.isCoherentIdeal hR
    show _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings
      (_root_.Desingularization.LogRegularModels.pullback X π) R
    unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hsncR ⊢
    rw [hpull]
    exact hsncR

end Desingularization.WeakFactorization.SncPreservation
